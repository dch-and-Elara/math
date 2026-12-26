import Gaussian.NoiseLaw
import Gaussian.QuantumValueFinite

namespace Journal.LinearControl

open Journal.Gaussian MeasureTheory
open scoped ENNReal

/-- Integrate the actual deterministic transcript by sampling the physical
source and an independent unit Gaussian channel noise. -/
theorem deterministic_noise_lintegral {d : ℕ} (p : DeterministicPolicy d) (σ : ℝ)
    {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂actualLaw σ p.toNonSignaling) =
      ∫⁻ x, ∫⁻ n, f ((x, n + p.sender x), (p.sender x, p.receiver (n + p.sender x)))
        ∂sourceLaw d 1 ∂sourceLaw d σ := by
  rw [p.actualLaw_lintegral σ hf]
  apply lintegral_congr
  intro x
  let g (n : Signal d) :=
    f ((x, n + p.sender x), (p.sender x, p.receiver (n + p.sender x)))
  have hg : Measurable g := by
    apply hf.comp
    have hy : Measurable (fun n : Signal d => n + p.sender x) := measurable_id.add measurable_const
    exact (measurable_const.prodMk hy).prodMk
      (measurable_const.prodMk (p.receiver_measurable.comp hy))
  rw [physical_noise_test hg]
  let h (y : Signal d) := noiseLikelihood (y - p.sender x) * f ((x, y), (p.sender x, p.receiver y))
  change (∫⁻ y, h y) = _
  rw [← lintegral_add_right_eq_self (μ := volume) h (p.sender x)]
  exact lintegral_congr (fun n => by simp [h, g, mul_comm])

#print axioms Journal.LinearControl.deterministic_noise_lintegral

end Journal.LinearControl
