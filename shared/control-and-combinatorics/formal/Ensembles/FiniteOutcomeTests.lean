
import Ensembles.PhysicalApproximation

namespace Journal.Gaussian

open MeasureTheory Set
open scoped ENNReal

/-- With a common finite action alphabet, entrywise probability error is
enough for the bounded-test estimate used by the physical-cost theorem. -/
theorem boundedTestError_of_atom_error {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (S : Finset α) {δ : ℝ≥0∞}
    (hμ : ∀ᵐ a ∂μ, a ∈ (S : Set α)) (hν : ∀ᵐ a ∂ν, a ∈ (S : Set α))
    (hδ : ∀ a ∈ S, μ {a} ≤ ν {a} + δ) :
    BoundedTestError μ ν ((S.card : ℝ≥0∞) * δ) := by
  intro B f _ hB
  have hμf : (∫⁻ a, f a ∂μ) = ∑ a ∈ S, f a * μ {a} := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hμ] using
      (lintegral_finset (μ := μ) S f)
  have hνf : (∫⁻ a, f a ∂ν) = ∑ a ∈ S, f a * ν {a} := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hν] using
      (lintegral_finset (μ := ν) S f)
  rw [hμf, hνf]
  calc
    _ ≤ ∑ a ∈ S, (f a * ν {a} + B * δ) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ f a * (ν {a} + δ) := mul_le_mul' le_rfl (hδ a ha)
        _ = f a * ν {a} + f a * δ := mul_add _ _ _
        _ ≤ _ := add_le_add le_rfl (mul_le_mul' (hB a) le_rfl)
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

/-- The actual Gaussian cost comparison when the two static policies have
a common finite action alphabet and uniformly close cell probabilities. -/
theorem policyCost_le_of_finite_atom_error {d : ℕ} {σ t R : ℝ}
    {p q : NonSignalingPolicy d} (S : Finset (ActionPair d)) {δ : ℝ≥0∞}
    (hR : 0 ≤ R) (hp : BoundedStaticActions p R) (hq : BoundedStaticActions q R)
    (hpS : ∀ xy, ∀ᵐ z ∂p.joint xy, z ∈ (S : Set (ActionPair d)))
    (hqS : ∀ xy, ∀ᵐ z ∂q.joint xy, z ∈ (S : Set (ActionPair d)))
    (hatom : ∀ xy z, z ∈ S → p.joint xy {z} ≤ q.joint xy {z} + δ) :
    policyCost σ t p ≤ policyCost σ t q +
      ((S.card : ℝ≥0∞) * δ) * ∫⁻ xy, physicalPayoffEnvelope R t xy ∂referenceLaw d σ :=
  policyCost_le_of_boundedTestError hR hp hq
    (fun xy => boundedTestError_of_atom_error S (hpS xy) (hqS xy) (h_atom xy))
where
  h_atom (xy : InputPair d) (z : ActionPair d) (hz : z ∈ S) :=
    hatom xy z hz

#print axioms boundedTestError_of_atom_error
#print axioms policyCost_le_of_finite_atom_error

end Journal.Gaussian
