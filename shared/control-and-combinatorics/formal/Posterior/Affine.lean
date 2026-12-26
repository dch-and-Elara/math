import Posterior.Square
import Gaussian.WitnessEffort

namespace Journal.Posterior

open Journal.Gaussian Journal.Receiver MeasureTheory
open scoped ENNReal

theorem affine_gain_eq_betaSlope (σ t : ℝ) :
    gain (affineSlope σ t * σ) = betaSlope σ t := by
  simp only [gain, variance, betaSlope, mul_pow]

theorem affine_observationPDF_eq_outputDensity (σ t : ℝ) (y : Signal 4) :
    observationPDF (affineSlope σ t * σ) y = outputDensity σ t y := by
  simp only [observationPDF, variance, outputDensity, mul_pow]

/-- Normalization of the actual affine observation density in the witness. -/
theorem affine_observation_lintegral (σ t : ℝ) (y : Signal 4) :
    (∫⁻ x, noiseLikelihood (y - affineSlope σ t • x) ∂sourceLaw 4 σ) =
      ENNReal.ofReal (outputDensity σ t y) := by
  rw [observation_lintegral, affine_observationPDF_eq_outputDensity]

theorem affine_observation_integral (σ t : ℝ) (y : Signal 4) :
    (∫ x, (noiseLikelihood (y - affineSlope σ t • x)).toReal ∂sourceLaw 4 σ) =
      outputDensity σ t y := by
  rw [observation_integral, affine_observationPDF_eq_outputDensity]

/-- The fixed-observation square decomposition used for affine tracking and
    for the inactive tracking term of the steering witness. -/
theorem affine_posterior_square (σ t : ℝ) (y v : Signal 4) :
    (∫ x, (noiseLikelihood (y - affineSlope σ t • x)).toReal *
      ‖affineSlope σ t • x - v‖ ^ 2 ∂sourceLaw 4 σ) =
      (∫ x, (noiseLikelihood (y - affineSlope σ t • x)).toReal *
        ‖affineSlope σ t • x - betaSlope σ t • y‖ ^ 2 ∂sourceLaw 4 σ) +
        outputDensity σ t y * ‖betaSlope σ t • y - v‖ ^ 2 := by
  simpa only [affine_gain_eq_betaSlope, affine_observationPDF_eq_outputDensity] using
    posterior_square σ (affineSlope σ t) y v

/-- The affine square decomposition in the physical model's cost type. -/
theorem affine_posterior_lintegral_square (σ t : ℝ) (y v : Signal 4) :
    (∫⁻ x, noiseLikelihood (y - affineSlope σ t • x) *
      ENNReal.ofReal (‖affineSlope σ t • x - v‖ ^ 2) ∂sourceLaw 4 σ) =
      (∫⁻ x, noiseLikelihood (y - affineSlope σ t • x) *
        ENNReal.ofReal (‖affineSlope σ t • x - betaSlope σ t • y‖ ^ 2) ∂sourceLaw 4 σ) +
        ENNReal.ofReal (outputDensity σ t y) * ENNReal.ofReal (‖betaSlope σ t • y - v‖ ^ 2) := by
  simpa only [affine_gain_eq_betaSlope, affine_observationPDF_eq_outputDensity] using
    posterior_lintegral_square σ (affineSlope σ t) y v

/-- The integrated tracking penalty. Its baseline term is measurable, so the
    nonnegative integral identity also covers infinite cost. -/
theorem affine_tracking_lintegral_split (σ t : ℝ) (v : Signal 4 → Signal 4) :
    (∫⁻ y, ∫⁻ x, noiseLikelihood (y - affineSlope σ t • x) *
      ENNReal.ofReal (‖affineSlope σ t • x - v y‖ ^ 2) ∂sourceLaw 4 σ) =
      (∫⁻ y, ∫⁻ x, noiseLikelihood (y - affineSlope σ t • x) *
        ENNReal.ofReal (‖affineSlope σ t • x - betaSlope σ t • y‖ ^ 2) ∂sourceLaw 4 σ) +
      ∫⁻ y, ENNReal.ofReal (outputDensity σ t y) * ENNReal.ofReal (‖betaSlope σ t • y - v y‖ ^ 2) := by
  have hdef : Measurable (fun p : Signal 4 × Signal 4 =>
      noiseLikelihood (p.1 - affineSlope σ t • p.2) *
        ENNReal.ofReal (‖affineSlope σ t • p.2 - betaSlope σ t • p.1‖ ^ 2)) :=
    ((noiseLikelihood_measurable 4).comp (by fun_prop)).mul (by fun_prop)
  have hbase : Measurable (fun y : Signal 4 => ∫⁻ x,
      noiseLikelihood (y - affineSlope σ t • x) *
        ENNReal.ofReal (‖affineSlope σ t • x - betaSlope σ t • y‖ ^ 2) ∂sourceLaw 4 σ) :=
    hdef.lintegral_prod_right'
  simp_rw [affine_posterior_lintegral_square σ t _ (v _)]
  exact lintegral_add_left hbase _

end Journal.Posterior

#print axioms Journal.Posterior.affine_observation_lintegral
#print axioms Journal.Posterior.affine_posterior_square
#print axioms Journal.Posterior.affine_posterior_lintegral_square
#print axioms Journal.Posterior.affine_tracking_lintegral_split
