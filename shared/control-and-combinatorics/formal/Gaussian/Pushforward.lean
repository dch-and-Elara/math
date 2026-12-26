import Gaussian.NoiseLaw
import Gaussian.ProjectedSource
import Gaussian.WitnessEffort

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

variable {d : ℕ} {τ : ℝ}

noncomputable def dilatedNoise (τ : ℝ) (x : Signal d) : ℝ :=
  (τ^d)⁻¹ * (noiseLikelihood (τ⁻¹ • x)).toReal

theorem noise_finite (x : Signal d) : noiseLikelihood x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem noise_positive (x : Signal d) : 0 < (noiseLikelihood x).toReal := by
  unfold noiseLikelihood
  rw [ENNReal.toReal_ofReal (by positivity)]
  positivity

theorem dilatedNoise_meas (τ : ℝ) (d : ℕ) : Measurable (dilatedNoise (d := d) τ) := by
  unfold dilatedNoise
  exact measurable_const.mul ((noiseLikelihood_measurable d).comp
    (show Measurable (fun x : Signal d => τ⁻¹ • x) by fun_prop)).ennreal_toReal

theorem dilatedNoise_integral (ht : 0 < τ) {g : Signal d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (dilatedNoise τ x) * g x) = ∫⁻ x, g x ∂sourceLaw d τ := by
  let f := fun x => noiseLikelihood (τ⁻¹ • x) * g x
  have hf : Measurable f := ((noiseLikelihood_measurable d).comp
    (show Measurable (fun x : Signal d => τ⁻¹ • x) by fun_prop)).mul hg
  have hp : 0 < (τ ^ d)⁻¹ := by positivity
  have hm : Measurable (fun x : Signal d => τ • x) := by fun_prop
  have h := lintegral_map (μ := volume) hf hm
  rw [Measure.map_addHaar_smul _ ht.ne', finrank_euclideanSpace_fin,
    lintegral_smul_measure,smul_eq_mul,abs_of_pos hp] at h
  have hid : sourceLaw d 1 = stdGaussian (Signal d) := by simp [sourceLaw, Measure.map_id']
  rw [sourceLaw, ← hid, lintegral_map hg hm,physical_noise_test (g := fun x => g (τ • x)) (hg.comp hm)]
  simp only [dilatedNoise, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal (noise_finite _),mul_assoc]
  rw [lintegral_const_mul _ hf, h]
  simp only [f, inv_smul_smul₀ ht.ne']

noncomputable def scalarDensity (τ : ℝ) (x : ℝ) :=
  τ⁻¹ * gaussianPDFReal 0 1 (x / τ)

theorem projected_dilatedNoise (ht : 0 < τ) {e : Signal d} (he : ‖e‖ = 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (dilatedNoise τ x) * g ⟪e,x⟫) =
    ∫⁻ v, ENNReal.ofReal (scalarDensity τ v) * g v := by
  have hme : Measurable (fun x : Signal d => ⟪e,x⟫) := by fun_prop
  rw [dilatedNoise_integral ht (g := fun x => g ⟪e,x⟫) (hg.comp hme), ← lintegral_map hg hme]
  have hu := unit_projection_law ht he
  have hh : (sourceLaw d τ).map (fun x => ⟪e,x⟫) = (gaussianReal 0 1).map (fun v => τ * v) := by
    rw [← hu.map_eq,Measure.map_map (by fun_prop) hu.measurable]
    simp only [Function.comp_def,projection,mul_div_cancel₀ _ ht.ne']
  rw [hh,gaussianReal_map_const_mul,mul_zero,gaussianReal_of_var_ne_zero _ (by
    simp only [mul_one,ne_eq]; exact fun h => (sq_pos_of_pos ht).ne' (congrArg NNReal.toReal h)),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  apply lintegral_congr
  intro v
  have h : scalarDensity τ v = gaussianPDFReal 0
      (NNReal.mk (τ^2) (sq_nonneg _) * (1 : ℝ≥0)) v := by
    unfold scalarDensity
    rw [div_eq_inv_mul,gaussianPDFReal_inv_mul ht.ne',mul_zero, abs_of_pos ht,inv_mul_cancel_left₀ ht.ne']
  simp only [h,gaussianPDF,Pi.mul_apply]

theorem projected_shiftedNoise (H : ℝ) {e : Signal d} (he : ‖e‖ = 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, noiseLikelihood (x-H • e) * g ⟪e,x⟫) =
      ∫⁻ v, gaussianPDF 0 1 (v-H) * g v := by
  let G := fun v => g (v+H)
  have hm : Measurable G := hg.comp (measurable_id.add measurable_const)
  have hp := unit_projection_law zero_lt_one he
  have h := lintegral_map (μ := sourceLaw d 1) hm hp.measurable
  rw [hp.map_eq, gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm,
    physical_noise_test (g := fun x => G (projection 1 e x)) (hm.comp hp.measurable)] at h
  rw [← lintegral_add_right_eq_self (μ := volume)
    (fun x => noiseLikelihood (x-H • e) * g ⟪e,x⟫) (H • e),
    ← lintegral_add_right_eq_self (μ := volume) (fun v => gaussianPDF 0 1 (v-H) * g v) H]
  simpa only [G, projection, div_one,Pi.mul_apply,add_sub_cancel_right,
    inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one] using h.symm

#print axioms projected_shiftedNoise
#print axioms projected_dilatedNoise
end Journal.Gaussian

