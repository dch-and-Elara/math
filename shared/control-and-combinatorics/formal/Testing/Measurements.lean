import Testing.Gentle
import Gaussian.FiniteQuantumModel
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace Journal.Testing

open Journal.Gaussian Journal.Shorting Journal.KernelBound
open MeasureTheory MeasureTheory.VectorMeasure Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

variable {d n : ℕ}

theorem alice_outcome_le_rho (p : FiniteQuantumMeasurements d n) (x : Signal d)
    {S : Set (Signal d)} (hS : MeasurableSet S) :
    p.alice.outcome x S ≼ p.rho := by
  change (p.rho - p.alice.outcome x S).PosSemidef
  rw [← p.alice_total x, ← VectorMeasure.of_compl hS]
  exact p.alice.positive x _ hS.compl

theorem bob_outcome_effect (p : FiniteQuantumMeasurements d n) (y : Signal d)
    {T : Set (Signal d)} (hT : MeasurableSet T) : IsEffect (p.bob.outcome y T) := by
  refine ⟨p.bob.positive y T hT, ?_⟩
  rw [← p.bob_total y, ← VectorMeasure.of_compl hT]
  exact p.bob.positive y _ hT.compl

/-- Borel output cells together with a single remainder outcome. -/
def withRemainder {I : Type*} (U : I → Set (Signal d)) : Option I → Set (Signal d)
  | none => (⋃ i, U i)ᶜ
  | some i => U i

theorem withRemainder_measurable {I : Type*} [Countable I] (U : I → Set (Signal d))
    (hU : ∀ i, MeasurableSet (U i)) : ∀ i, MeasurableSet (withRemainder U i)
  | none => (MeasurableSet.iUnion hU).compl
  | some i => hU i

theorem withRemainder_disjoint {I : Type*} (U : I → Set (Signal d))
    (hU : Pairwise (fun i j => Disjoint (U i) (U j))) :
    Pairwise (fun i j => Disjoint (withRemainder U i) (withRemainder U j)) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      exact (disjoint_compl_left (a := ⋃ k, U k)).mono_right (subset_iUnion U j)
  | some i =>
    cases j with
    | none =>
      exact (disjoint_compl_right (a := ⋃ k, U k)).mono_left (subset_iUnion U i)
    | some j =>
      exact hU (fun h => hij (congrArg some h))

theorem withRemainder_iUnion {I : Type*} (U : I → Set (Signal d)) :
    (⋃ i, withRemainder U i) = univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ ⋃ i, U i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨some i, hi⟩
  · exact ⟨none, hx⟩

/-- A sector measurement is the actual receiver operator measure at the chosen
observation, coarsened to the output cells and the remainder. -/
def sectorEffect {I : Type*} (p : FiniteQuantumMeasurements d n) (y : Signal d)
    (U : I → Set (Signal d)) (i : Option I) : QuantumMatrix n :=
  p.bob.outcome y (withRemainder U i)

theorem sectorEffect_posSemidef {I : Type*} [Fintype I]
    (p : FiniteQuantumMeasurements d n) (y : Signal d) (U : I → Set (Signal d))
    (hU : ∀ i, MeasurableSet (U i)) (i : Option I) : (sectorEffect p y U i).PosSemidef := by
  classical
  exact p.bob.positive y _ (withRemainder_measurable U hU i)

theorem sectorEffect_sum {I : Type*} [Fintype I]
    (p : FiniteQuantumMeasurements d n) (y : Signal d) (U : I → Set (Signal d))
    (hU : ∀ i, MeasurableSet (U i)) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∑ i, sectorEffect p y U i = 1 := by
  classical
  have h := (p.bob.outcome y).of_disjoint_iUnion (withRemainder_measurable U hU)
    (withRemainder_disjoint U hdisj)
  rw [withRemainder_iUnion, p.bob_total, tsum_fintype] at h
  exact h.symm

/-- The tracking loss on a Borel sender cell at a fixed source and observation,
before the likelihood reweighting. -/
noncomputable def staticCellTracking (p : FiniteQuantumPolicy d n) (x y : Signal d)
    (S : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ uv in S ×ˢ univ, ENNReal.ofReal (‖uv.1 - uv.2‖ ^ 2) ∂p.joint (x, y)

/-- A separation on the wrong outcome controls its Born probability by the
actual static tracking integral on the sender cell. -/
theorem born_rectangle_tracking_lower (p : FiniteQuantumPolicy d n) (x y : Signal d)
    {S T : Set (Signal d)} (hS : MeasurableSet S) (hT : MeasurableSet T) {δ : ℝ}
    (hsep : ∀ u ∈ S, ∀ v ∈ T, δ ≤ ‖u - v‖ ^ 2) :
    ENNReal.ofReal δ *
      ENNReal.ofReal (tracePair (p.alice.outcome x S) (p.bob.outcome y T)) ≤
      staticCellTracking p x y S := by
  let μ := (p.joint (x, y)).restrict (S ×ˢ (univ : Set (Signal d)))
  let f := (S ×ˢ T).indicator (fun _ : Signal d × Signal d => ENNReal.ofReal δ)
  have hle (z : Signal d × Signal d) : f z ≤ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
    by_cases hz : z ∈ S ×ˢ T
    · rw [show f z = ENNReal.ofReal δ from Set.indicator_of_mem hz _]
      exact ENNReal.ofReal_le_ofReal (hsep z.1 hz.1 z.2 hz.2)
    · rw [show f z = 0 from Set.indicator_of_notMem hz _]
      exact bot_le
  have h := lintegral_mono (μ := μ) hle
  change (∫⁻ z, (S ×ˢ T).indicator (fun _ => ENNReal.ofReal δ) z ∂μ) ≤ _ at h
  rw [lintegral_indicator_const (hS.prod hT), show μ (S ×ˢ T) = p.joint (x, y) (S ×ˢ T) by
    rw [Measure.restrict_apply (hS.prod hT)]
    exact congrArg (p.joint (x, y)) (Set.inter_eq_left.mpr (Set.prod_mono Subset.rfl (subset_univ _))),
    p.born_rectangle x y S T hS hT] at h
  exact h

/-- The two errors of the binary midpoint test, obtained directly from the
receiver's Borel outcome and the original Born rule. -/
theorem midpoint_test_errors_of_tracking (p : FiniteQuantumPolicy d n) (x₁ x₂ y : Signal d)
    {S₁ S₂ T : Set (Signal d)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hT : MeasurableSet T) {δ : ℝ}
    (h₁ : ∀ u ∈ S₁, ∀ v ∈ Tᶜ, δ ≤ ‖u - v‖ ^ 2)
    (h₂ : ∀ u ∈ S₂, ∀ v ∈ T, δ ≤ ‖u - v‖ ^ 2) :
    let F := p.bob.outcome y T
    IsEffect F ∧
      ENNReal.ofReal δ * ENNReal.ofReal
        (tracePair (p.alice.outcome x₁ S₁) (1 - F) +
          tracePair (p.alice.outcome x₂ S₂) F) ≤
        staticCellTracking p x₁ y S₁ + staticCellTracking p x₂ y S₂ := by
  let F := p.bob.outcome y T
  have hF : IsEffect F := bob_outcome_effect p.toFiniteQuantumMeasurements y hT
  have ht₁ := born_rectangle_tracking_lower p x₁ y hS₁ hT.compl h₁
  have ht₂ := born_rectangle_tracking_lower p x₂ y hS₂ hT h₂
  rw [VectorMeasure.of_compl hT, p.bob_total y] at ht₁
  refine ⟨hF, ?_⟩
  rw [ENNReal.ofReal_add
    (tracePair_nonneg (p.alice.positive x₁ S₁ hS₁) hF.2)
    (tracePair_nonneg (p.alice.positive x₂ S₂ hS₂) hF.1), mul_add]
  exact add_le_add ht₁ ht₂

#print axioms sectorEffect_sum
#print axioms midpoint_test_errors_of_tracking

end Journal.Testing
