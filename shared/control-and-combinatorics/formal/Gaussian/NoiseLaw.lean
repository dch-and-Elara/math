import Gaussian.PhysicalLaw
import Mathlib.MeasureTheory.Integral.Pi

namespace Journal.Gaussian
open MeasureTheory ProbabilityTheory WithLp Set
open scoped ENNReal

theorem product_noiseLaw (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
    (volume : Measure (Fin d → ℝ)).withDensity (fun x => noiseLikelihood (toLp 2 x)) := by
  apply Measure.pi_eq
  intro s hs
  have hI : Integrable (fun x : Fin d → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [noiseLikelihood_toLp]
  rw [← ofReal_integral_eq_lintegral_ofReal hI.restrict
    (ae_of_all _ fun _ => Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _))]
  change ENNReal.ofReal (∫ x in univ.pi s, ∏ i, gaussianPDFReal 0 1 (x i)
    ∂Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun _ : Fin d => gaussianPDFReal 0 1), ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ =>
      (gaussianReal_apply_eq_integral 0 (by norm_num) (s i)).symm
  · exact fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- The auxiliary standard source used in projection bounds is exactly the
noise measure appearing in the physical channel likelihood. -/
theorem physical_noiseLaw (d : ℕ) :
    sourceLaw d 1 = (volume : Measure (Signal d)).withDensity noiseLikelihood := by
  have hvol := PiLp.volume_preserving_toLp (Fin d)
  have hs : sourceLaw d 1 = stdGaussian (Signal d) := by
    simp [sourceLaw,Measure.map_id']
  rw [hs, ← map_pi_eq_stdGaussian, product_noiseLaw]
  ext s hs
  rw [Measure.map_apply hvol.measurable hs,withDensity_apply _ (hvol.measurable hs),
    withDensity_apply _ hs, ← hvol.map_eq, ← lintegral_indicator hs,
    lintegral_map ((noiseLikelihood_measurable d).indicator hs) hvol.measurable,
    ← lintegral_indicator (hvol.measurable hs)]
  apply lintegral_congr
  intro x
  by_cases hx : toLp 2 x ∈ s
  · exact (indicator_of_mem (show x ∈ toLp 2 ⁻¹' s from hx) _).trans (indicator_of_mem hx _).symm
  · exact (indicator_of_notMem (show x ∉ toLp 2 ⁻¹' s from hx) _).trans (indicator_of_notMem hx _).symm

theorem physical_noise_test {d : ℕ} {g : Signal d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ n, g n ∂sourceLaw d 1) = ∫⁻ n, noiseLikelihood n * g n := by
  rw [physical_noiseLaw,lintegral_withDensity_eq_lintegral_mul _ (noiseLikelihood_measurable _) hg]
  rfl

#print axioms physical_noise_test
end Journal.Gaussian

