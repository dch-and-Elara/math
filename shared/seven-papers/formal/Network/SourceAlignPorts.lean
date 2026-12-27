import Network.SourceIndex
import Network.SourceCoupling
import Network.AlignMain

namespace Network.Source
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

variable {s : ℕ} {V : Type} (S : SideGraph V) (e : V ≃ Fin s)
  {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

abbrev SourceCoord (d : Fin s → ℕ) := Σ i, Fin (d i)

def unflatten (x : Align.Vec (SourceCoord d)) : Source d := fun i k => x ⟨i,k⟩

private def decoderPorts (i : Fin s) (w : Block (b 0)) (x : Align.Vec (SourceCoord d)) :
    let G := indexDAG (numberedSide S e)
    Inputs G (fun i => Block (d i)) (fun v => Block (outputDim G d b v)) i.succ :=
  (fun j => unflatten x j.val, fun v k => w (Fin.cast (by
    have h : v.val = 0 := by simpa [indexDAG] using v.property
    simp [outputDim,indexDAG,h]) k))

noncomputable def alignCode (f : Analog (indexDAG (numberedSide S e)) d b) :
    Align.Code S (fun i : SourceCoord d => e.symm i.1) (Fin (b 0)) where
  send x := run (indexDAG (numberedSide S e)) f (unflatten x) 0
  read w x j := f j.1.succ (decoderPorts S e j.1 w x) (Fin.cast (by simp [outputDim,indexDAG]) j.2)

theorem alignCode_gain {f : Analog (indexDAG (numberedSide S e)) d b} {L : Fin (s+1) → NNReal}
    (hL : Gains (indexDAG (numberedSide S e)) L f) {K : ℝ}
    (hK : ∀ v, (L v:ℝ) ≤ K) (hK' : (runGain (indexDAG (numberedSide S e)) L 0:ℝ) ≤ K) :
    Align.Gain (alignCode S e f) K := by
  let G := indexDAG (numberedSide S e)
  let C := alignCode S e f
  have hu {x y : Align.Vec (SourceCoord d)} {R : ℝ} (hR : 0 ≤ R)
      (h : ∀ i, |x i - y i| ≤ R) : dist (unflatten x) (unflatten y) ≤ R :=
    (dist_pi_le_iff hR).mpr fun i => (dist_pi_le_iff hR).mpr fun k => by
      simpa [unflatten,Real.dist_eq] using h ⟨i,k⟩
  have hs : Continuous (fun x : Align.Vec (SourceCoord d) => unflatten x) := by
    unfold unflatten
    fun_prop
  constructor
  · intro x y R hR h i
    change |run G f (unflatten x) 0 i-run G f (unflatten y) 0 i| ≤ K*R
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans (((run_gain G hL 0).dist_le_mul _ _).trans
      (mul_le_mul hK' (hu hR h) dist_nonneg ((runGain G L 0).coe_nonneg.trans hK')))
  · intro w w' x y j R hR hw hx
    let v := j.1.succ
    let readPort := decoderPorts S e (b := b) (d := d) j.1
    have hp : dist (readPort w x) (readPort w' y) ≤ R := by
      rw [Prod.dist_eq,max_le_iff]
      refine ⟨(dist_pi_le_iff hR).mpr fun i => (dist_pi_le_iff hR).mpr fun k => ?_,
        (dist_pi_le_iff hR).mpr fun i => (dist_pi_le_iff hR).mpr fun k => ?_⟩
      · have hi : e.symm i.val ∈ S (e.symm j.1) := by
          have hm : i.val ∈ numberedSide S e j.1 := by simpa [G,v,indexDAG] using i.property
          obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hm
          simpa [← he] using hz
        simpa [readPort,decoderPorts,unflatten,Real.dist_eq] using hx ⟨i.val,k⟩ hi
      · simpa [readPort,decoderPorts,Real.dist_eq] using hw (Fin.cast _ k)
    rw [← Real.dist_eq]
    change dist (f v (readPort w x) _) (f v (readPort w' y) _) ≤ _
    exact (dist_le_pi_dist _ _ _).trans (((hL v).dist_le_mul _ _).trans
      (mul_le_mul (hK v) hp dist_nonneg ((L v).coe_nonneg.trans (hK v))))
  · exact (run_gain G hL 0).continuous.comp hs
  · simp only [alignCode]
    apply continuous_pi
    intro j
    have hp : Continuous (fun p : Block (b 0) × Align.Vec (SourceCoord d) =>
        decoderPorts S e j.1 p.1 p.2) := by
      unfold decoderPorts unflatten
      fun_prop
    exact (continuous_apply _).comp ((hL j.1.succ).continuous.comp hp)

theorem alignCode_realized {f : Analog (indexDAG (numberedSide S e)) d b}
    (x : Align.Vec (SourceCoord d)) (j : SourceCoord d) :
    let G := indexDAG (numberedSide S e)
    (alignCode S e f).read ((alignCode S e f).send x) x j =
      run G f (unflatten x) j.1.succ (Fin.cast (by simp [outputDim,indexDAG]) j.2) := by
  dsimp only
  let G := indexDAG (numberedSide S e)
  rw [run_ports]
  simp only [alignCode]
  congr 2
  apply Prod.ext
  · rfl
  · funext v
    obtain ⟨v,hv⟩ := v
    have h : v = 0 := by simpa [G,indexDAG] using hv
    subst v
    rfl

#print axioms Network.Source.alignCode_gain
#print axioms Network.Source.alignCode_realized
end Network.Source
