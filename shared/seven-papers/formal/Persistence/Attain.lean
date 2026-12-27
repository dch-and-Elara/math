import Persistence.Main
import Width.Attainment

open Matrix Filter Set MeasureTheory Width
open scoped Topology BigOperators Classical ENNReal Function
namespace Persistence
noncomputable section

variable {L I : Type} [Fintype I] [DecidableEq I] [Countable L]
    [TopologicalSpace L] [DiscreteTopology L] [MeasurableSpace L] [BorelSpace L]

def ofCone (G : ConeGauge I) (B : L → Matrix I I ℝ)
    (hB : ∀ l i j, 0 ≤ B l i j)
    (hcontract : ∀ l (u : I → ℝ), (∀ i, 0 ≤ u i) → G.V (B l *ᵥ u) ≤ G.V u) :
    Gauge B (fun x : G.unit => x.val) where
  N := G.V
  continuous := G.continuous
  coord := continuous_subtypeVal
  zero := by simpa using G.hom 0 0 le_rfl (fun _ => le_rfl)
  pos := G.pos
  scale y h c hc := G.hom c y hc h
  unit x := x.property.2
  cone x := x.property.1
  onto y hy hu := ⟨⟨y,hy,hu⟩,rfl⟩
  matrix := hB
  decreases := hcontract

/-- Countably many matrices. Each of their positive unit trajectories is
sampled in a stationary law. No full-support or ergodicity assumption. -/
theorem stationary_attainment (G : ConeGauge I) (B : L → Matrix I I ℝ)
    (hB : ∀ l i j, 0 ≤ B l i j)
    (hcontract : ∀ l (u : I → ℝ), (∀ i, 0 ≤ u i) → G.V (B l *ᵥ u) ≤ G.V u)
    (tests : Finset (MvPolynomial I ℝ))
    (hdesc : ∀ u ∈ G.unit, ∀ y,
      (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval u p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval u p)) → y ∈ G.unit)
    (μ : ProbabilityMeasure (Path L G.unit))
    (hinv : ∀ t, MeasurePreserving (shiftPath t) μ.toMeasure μ.toMeasure)
    (he : ∀ᵐ p ∂μ.toMeasure, ∀ t : ℤ, B (p t).1 *ᵥ (p t).2.val = (p (t+1)).2.val) :
    ∃ (n : ℕ) (word : ℕ → L) (u : I → ℝ), 0 < n ∧ u ≠ 0 ∧ matrixWord (B ∘ word) n *ᵥ u = u := by
  let _ : CompactSpace G.unit := isCompact_iff_compactSpace.mp G.compact_unit
  obtain ⟨ν,S,D,ell,w,Q,j,a,hl,hm,hpos,_,_,ha,hQ,hcol,hd⟩ :=
    positive_column (ofCone G B hB hcontract) μ ⟨hinv,he⟩
  let lab (p : Path L G.unit) := (p 0).1
  let x (p : Path L G.unit) := (p 0).2.val
  have ml : Measurable lab := (continuous_fst.comp (continuous_apply 0)).measurable
  have mx : Measurable x :=
    (continuous_subtypeVal.comp (continuous_snd.comp (continuous_apply 0))).measurable
  refine attainment_of_positive_column_return ν.toMeasure (shiftPath 1) (hl.1 1)
    lab ml B hB x mx G ?_ tests hdesc D hm hpos S j a ha ell Q hQ hcol ?_ ?_ ?_
  · filter_upwards [hl.2] with p hp k
    refine ⟨(((shiftPath 1)^[k] p) 0).2.property,?_⟩
    simpa only [lab,x,shift_iterate,shiftPath,zero_add,Nat.cast_add,Nat.cast_one] using hp k
  · intro p hp
    obtain ⟨hs,_,hle,_⟩ := hd p hp
    refine ⟨fun i hi => (in_mask (fun z : G.unit => z.val) (p 0).2 i).mp (by rw [hs]; exact hi),?_,hle⟩
    intro i hi
    refine le_antisymm (le_of_not_gt (fun h => hi ?_)) ((p 0).2.property.1 i)
    rw [← hs,in_mask]
    exact h
  · intro p hp i hi
    have hs := (hd p hp).2.1
    simp only [x,shift_iterate,shiftPath,zero_add]
    refine le_antisymm (le_of_not_gt (fun h => hi ?_)) ((p ell).2.property.1 i)
    rw [← hs,in_mask]
    exact h
  · intro p hp
    simpa only [lab,shift_iterate,shiftPath,zero_add,letters,Function.comp_def] using (hd p hp).2.2.2.2

#print axioms stationary_attainment
end
end Persistence
