import Network.SourceIndex
import Network.SourceCoupling

namespace Network.Source
open Set MeasureTheory
open scoped ENNReal

variable {s : ℕ} (S : SideInfo s)

/-- One broadcast and a decoder whose input contains precisely its raw side groups. -/
structure IndexFamily (X : Fin s → Type) (W : Type) where
  send : (∀ i, X i) → W
  read : ∀ i, W × (∀ j : S i, X j) → X i

variable {X : Fin s → Type} {W : Type} {Y : Fin (s+1) → Type}

def IndexFamily.diagram (f : IndexFamily S X W) (e₀ : Y 0 ≃ W)
    (e : ∀ i, Y i.succ ≃ X i) : Diagram (indexDAG S) X Y :=
  Fin.cases (motive := fun v => Inputs (indexDAG S) X Y v → Y v)
    (fun p => e₀.symm (f.send (fun i => p.1 ⟨i,Finset.mem_univ _⟩)))
    (fun i p => (e i).symm (f.read i (e₀ (p.2 ⟨0,by simp [indexDAG]⟩),
      fun j => p.1 ⟨j.val,by exact j.property⟩)))

theorem IndexFamily.diagram_wire (f : IndexFamily S X W) (e₀ : Y 0 ≃ W)
    (e : ∀ i, Y i.succ ≃ X i) (x : ∀ i, X i) :
    run (indexDAG S) (f.diagram S e₀ e) x 0 = e₀.symm (f.send x) := by
  rw [run_ports]
  rfl

theorem IndexFamily.diagram_read (f : IndexFamily S X W) (e₀ : Y 0 ≃ W)
    (e : ∀ i, Y i.succ ≃ X i) (x : ∀ i, X i) (i : Fin s) :
    e i (run (indexDAG S) (f.diagram S e₀ e) x i.succ) = f.read i (f.send x, fun j => x j) := by
  rw [run_ports]
  change e i ((e i).symm (f.read i (e₀ (run (indexDAG S) (f.diagram S e₀ e) x 0),_))) = _
  rw [Equiv.apply_symm_apply, f.diagram_wire S, Equiv.apply_symm_apply]
  rfl

variable {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

theorem index_demand (i : Fin s) : (indexDAG S).demand i.succ = some i := rfl

def indexIncoming (i : Fin s) : (indexDAG S).incoming i.succ := ⟨0,by simp [indexDAG]⟩

def realReadPorts (i : Fin s) (w : Block (b 0)) (x : ∀ j : S i, Block (d j)) :
    Inputs (indexDAG S) (fun i => Block (d i)) (fun v => Block (outputDim (indexDAG S) d b v)) i.succ :=
  (fun j => x ⟨j.val,by simpa [indexDAG] using j.property⟩, fun v k => w (Fin.cast (by
    have h : v.val = 0 := by simpa [indexDAG] using v.property
    simp [outputDim,indexDAG,h]) k))

/-- Constant wire translation keeps all realized receiver values unchanged. -/
def readIndex (f : Analog (indexDAG S) d b) (shift : Block (b 0)) :
    IndexFamily S (fun i => Block (d i)) (Block (b 0)) where
  send x := (show Block (b 0) from run (indexDAG S) f x 0) - shift
  read i p := f i.succ (realReadPorts S i (p.1 + shift) p.2)

theorem readIndex_gains (f : Analog (indexDAG S) d b) (shift : Block (b 0))
    {L : Fin (s+1) → NNReal} (hL : Gains (indexDAG S) L f) :
    LipschitzWith (runGain (indexDAG S) L 0) (readIndex S f shift).send ∧
      ∀ i, LipschitzWith (L i.succ) ((readIndex S f shift).read i) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun i => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · change dist ((show Block (b 0) from run (indexDAG S) f x 0) - shift)
      ((show Block (b 0) from run (indexDAG S) f y 0) - shift) ≤ _
    rw [dist_sub_right]
    exact (run_gain (indexDAG S) hL 0).dist_le_mul x y
  · apply ((hL i.succ).dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ (L i.succ).coe_nonneg
    rw [Prod.dist_eq,max_le_iff]
    constructor
    · apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      exact (dist_le_pi_dist x.2 y.2 ⟨j.val,j.property⟩).trans (le_max_right _ _)
    · apply (dist_pi_le_iff dist_nonneg).mpr
      intro v
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro k
      exact (by simpa [realReadPorts,Pi.add_apply,dist_add_right] using
        dist_le_pi_dist x.1 y.1 (Fin.cast _ k) : _ ≤ dist x.1 y.1).trans (le_max_left _ _)

theorem readIndex_run (f : Analog (indexDAG S) d b) (shift : Block (b 0))
    (x : Source d) (i : Fin s) : (readIndex S f shift).read i ((readIndex S f shift).send x, fun j => x j) =
      run (indexDAG S) f x i.succ := by
  rw [run_ports]
  change f i.succ (realReadPorts S i ((show Block (b 0) from run (indexDAG S) f x 0) - shift + shift) _) = _
  rw [sub_add_cancel]
  apply congrArg (f i.succ)
  apply Prod.ext
  · rfl
  · funext v
    obtain ⟨v,hv⟩ := v
    have he : v = 0 := by simpa [indexDAG] using hv
    subst v
    rfl

def indexDemands : DemandGate (indexDAG S) ≃ Fin s where
  toFun := demandGroup _
  invFun i := ⟨i.succ,rfl⟩
  left_inv := by
    rintro ⟨v,hv⟩
    cases v using Fin.cases with
    | zero => simp [indexDAG] at hv
    | succ i => rfl
  right_inv _ := rfl

theorem indexLoss (f : Analog (indexDAG S) d b) (shift : Block (b 0)) (x : Source d) :
    normalizedSquareError (indexDAG S) f x = (↑(∑ i, d i) : ℝ≥0∞)⁻¹ *
      ∑ i, ∑ k : Fin (d i), ENNReal.ofReal
        (((readIndex S f shift).read i ((readIndex S f shift).send x,fun j => x j) k - x i k)^2) := by
  unfold normalizedSquareError
  congr 1
  apply Fintype.sum_equiv (indexDemands S)
  rintro ⟨v,hv⟩
  cases v using Fin.cases with
  | zero => simp [indexDAG] at hv
  | succ i =>
    rw [readIndex_run]
    rfl

#print axioms Network.Source.indexLoss
end Network.Source
