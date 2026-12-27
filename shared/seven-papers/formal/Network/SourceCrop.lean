import Network.SourceCoupling
import Network.SourceZoom
import Mathlib.Probability.Independence.InfinitePi

namespace Network.Source
open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology

variable {s n : ℕ} (G : Topology s n) {d k : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def fillBlock {p q : ℕ} (e : Fin p ↪ Fin q) (a : Block q) (x : Block p) : Block q :=
  fun j => if h : j ∈ range e then x h.choose else a j

@[simp] theorem fillBlock_at {p q : ℕ} (e : Fin p ↪ Fin q) (a : Block q) (x : Block p) (i : Fin p) :
    fillBlock e a x (e i) = x i := by
  unfold fillBlock
  rw [dite_eq_left (mem_range_self i)]
  congr 1
  exact e.injective (mem_range_self i |>.choose_spec)

theorem fillBlock_dist {p q : ℕ} (e : Fin p ↪ Fin q) (a : Block q) (x y : Block p) :
    dist (fillBlock e a x) (fillBlock e a y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  unfold fillBlock
  split <;> rename_i h
  · exact dist_le_pi_dist x y h.choose
  · simp

noncomputable def fillSource (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d) (x : Source k) : Source d :=
  fun i => fillBlock (e i) (a i) (x i)

def cropCoordinates (e : ∀ i, Fin (k i) ↪ Fin (d i)) (v : Fin n) :
    Fin (outputDim G k b v) ↪ Fin (outputDim G d b v) :=
  Option.rec (motive := fun t => Fin (t.elim (b v) k) ↪ Fin (t.elim (b v) d))
    (Function.Embedding.refl _) e (G.demand v)

def wireRestore {v : Fin n} (hv : G.demand v = none) :
    Fin (outputDim G d b v) ≃ Fin (outputDim G k b v) :=
  finCongr (by simp [outputDim,hv])

theorem cropWire (e : ∀ i, Fin (k i) ↪ Fin (d i)) {v : Fin n} (hv : G.demand v = none)
    (j : Fin (outputDim G d b v)) : cropCoordinates G e v (wireRestore G (d := d) (k := k) (b := b) hv j) = j := by
  have h (t : Option (Fin s)) (ht : t = none) (j : Fin (t.elim (b v) d)) :
      Option.rec (motive := fun t => Fin (t.elim (b v) k) ↪ Fin (t.elim (b v) d))
        (Function.Embedding.refl _) e t (Fin.cast (by cases ht; rfl) j) = j := by
    subst t
    rfl
  exact h _ hv j

theorem cropWanted (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d) (x : Source k)
    {v : Fin n} {i : Fin s} (hv : G.demand v = some i) (j : Fin (outputDim G k b v)) :
    wanted G hv (fillSource e a x) (cropCoordinates G e v j) = wanted G hv x j := by
  have h (t : Option (Fin s)) (ht : t = some i) (j : Fin (t.elim (b v) k)) :
      fillBlock (e i) (a i) (x i) (Fin.cast (by cases ht; rfl)
        (Option.rec (motive := fun t => Fin (t.elim (b v) k) ↪ Fin (t.elim (b v) d))
          (Function.Embedding.refl _) e t j)) = x i (Fin.cast (by cases ht; rfl) j) := by
    subst t
    exact fillBlock_at (e i) (a i) (x i) j
  exact h _ hv j

noncomputable def cropPorts (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d) (v : Fin n)
    (p : Inputs G (fun i => Block (k i)) (fun w => Block (outputDim G k b w)) v) :
    Inputs G (fun i => Block (d i)) (fun w => Block (outputDim G d b w)) v :=
  (fun i => fillBlock (e i) (a i) (p.1 i),
    fun w j => p.2 w (wireRestore G (G.incomingWire v w w.property) j))

noncomputable def cropDiagram (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d)
    (f : Analog G d b) : Analog G k b := fun v p j => f v (cropPorts G e a v p) (cropCoordinates G e v j)

theorem crop_gains (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d) {f : Analog G d b}
    {L : Fin n → NNReal} (hL : Gains G L f) : Gains G L (cropDiagram G e a f) := by
  intro v
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (L v).coe_nonneg dist_nonneg)).mpr
  intro j
  change dist (f v (cropPorts G e a v x) (cropCoordinates G e v j))
    (f v (cropPorts G e a v y) (cropCoordinates G e v j)) ≤ _
  refine (dist_le_pi_dist _ _ _).trans (((hL v).dist_le_mul _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (L v).coe_nonneg
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    exact (fillBlock_dist (e i) (a i) (x.1 i) (y.1 i)).trans
      ((dist_le_pi_dist _ _ i).trans (le_max_left _ _))
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro w
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    unfold cropPorts
    refine (dist_le_pi_dist (x.2 w) (y.2 w) _).trans ((dist_le_pi_dist x.2 y.2 w).trans ?_)
    rw [Prod.dist_eq]
    exact le_max_right _ _

theorem crop_run (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d) (f : Analog G d b) (x : Source k)
    (v : Fin n) (j : Fin (outputDim G k b v)) :
    run G (cropDiagram G e a f) x v j = run G f (fillSource e a x) v (cropCoordinates G e v j) := by
  let y (w : Fin n) (l : Fin (outputDim G k b w)) :=
    run G f (fillSource e a x) w (cropCoordinates G e w l)
  apply congrFun (run_unique G _ x y _ v) j
  intro w
  funext l
  change run G f (fillSource e a x) w (cropCoordinates G e w l) = f w _ (cropCoordinates G e w l)
  rw [run_ports]
  congr 2
  apply Prod.ext
  · rfl
  · funext u t
    change run G f (fillSource e a x) u t = run G f (fillSource e a x) u
      (cropCoordinates G e u (wireRestore G (G.incomingWire w u u.property) t))
    rw [cropWire]

theorem crop_loss (e : ∀ i, Fin (k i) ↪ Fin (d i)) (a : Source d) (f : Analog G d b) (x : Source k)
    (h : (∑ i, k i) ≠ 0) : normalizedSquareError G (cropDiagram G e a f) x ≤
      ((↑(∑ i, k i) : ℝ≥0∞)⁻¹ * ↑(∑ i, d i)) * normalizedSquareError G f (fillSource e a x) := by
  have hd : (∑ i, k i) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => by
    simpa using Fintype.card_le_of_embedding (e i)
  have hd' : (↑(∑ i, d i) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt ((Nat.pos_of_ne_zero h).trans_le hd)
  unfold normalizedSquareError
  rw [mul_assoc,← mul_assoc (↑(∑ i, d i) : ℝ≥0∞),
    ENNReal.mul_inv_cancel hd' (by finiteness),one_mul]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro v _
  let I := cropCoordinates G (b := b) e v
  let c (j : Fin (outputDim G d b v)) := ENNReal.ofReal
    ((run G f (fillSource e a x) v j - wanted G (demandGroup_spec G v) (fillSource e a x) j)^2)
  calc
    _ = ∑ j, c (I j) := Finset.sum_congr rfl fun j _ => by
      unfold c I
      rw [crop_run, cropWanted G e a x (demandGroup_spec G v)]
    _ = ∑ j ∈ Finset.univ.map I, c j := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)

theorem project_iid {μ : Measure ℝ} [IsProbabilityMeasure μ] (e : ∀ i, Fin (k i) ↪ Fin (d i)) :
    MeasurePreserving (fun x : Source d => fun i j => x i (e i j)) (iidSource μ d) (iidSource μ k) := by
  unfold iidSource
  refine measurePreserving_pi (fun i => Measure.pi fun _ : Fin (d i) => μ)
    (fun i => Measure.pi fun _ : Fin (k i) => μ) (f := fun i (x : Block (d i)) j => x (e i j)) ?_
  intro i
  refine ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (e i j),?_⟩
  simp only [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (e i).injective

#print axioms Network.Source.crop_loss
end Network.Source
