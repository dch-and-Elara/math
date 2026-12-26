import WindowProjection.Coordinates
import Window.Physical

namespace Journal.WindowProjection

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Window
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The overlap of the two actual one-dimensional Gaussian densities on
the unscaled parallel window. -/
def scalarOverlapOn (P H Y b : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (Y - b) (Y + b), ENNReal.ofReal (overlapFactor (phi s) (P * phi (s - H)))

private def relativeOverlap (P H s : ℝ) : ℝ :=
  overlapFactor 1 (P * (phi (s - H) / phi s))

private theorem continuous_phi : Continuous phi := by
  rw [show phi = fun s => phi 0 * Real.exp (-s ^ 2 / 2) from funext phi_eq]
  fun_prop

private theorem relativeOverlap_measurable (P H : ℝ) : Measurable (relativeOverlap P H) := by
  have hφ := continuous_phi.measurable
  unfold relativeOverlap overlapFactor
  fun_prop

private theorem ofReal_overlap_scale {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ENNReal.ofReal (overlapFactor a (a * b)) =
      ENNReal.ofReal a * ENNReal.ofReal (overlapFactor 1 b) := by
  rcases hb.eq_or_lt with h | h
  · simp [← h, overlapFactor]
  · rw [← ENNReal.ofReal_mul ha.le]
    congr 1
    simpa only [mul_one] using overlap_homogeneous ha zero_lt_one h

private theorem likelihood_toReal {d : ℕ} (y : Signal d) :
    (noiseLikelihood y).toReal = Real.exp (-(‖y‖ ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d := by
  unfold noiseLikelihood
  rw [ENNReal.toReal_ofReal (by positivity)]

private theorem likelihood_toReal_pos (y : Signal d) : 0 < (noiseLikelihood y).toReal := by
  rw [likelihood_toReal]
  positivity

/-- The likelihood ratio is determined by the parallel coordinate, so both
densities have the same orthogonal factor. -/
theorem likelihood_ratio_longitudinal {e : Signal d} (he : ‖e‖ = 1) (H : ℝ) (y : Signal d) :
    (noiseLikelihood (y - H • e)).toReal =
      (noiseLikelihood y).toReal * (phi (longitudinal e y - H) / phi (longitudinal e y)) := by
  rw [likelihood_toReal, likelihood_toReal, phi_ratio, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs, real_inner_smul_right,
    real_inner_comm e y]
  unfold longitudinal
  ring

private theorem physical_overlap_density {e : Signal d} (he : ‖e‖ = 1)
    {P : ℝ} (hP : 0 ≤ P) (H : ℝ) (y : Signal d) :
    ENNReal.ofReal (overlapFactor (noiseLikelihood y).toReal
        (P * (noiseLikelihood (y - H • e)).toReal)) =
      noiseLikelihood y * ENNReal.ofReal (relativeOverlap P H (longitudinal e y)) := by
  rw [likelihood_ratio_longitudinal he, mul_left_comm P]
  have hb : 0 ≤ P * (phi (longitudinal e y - H) / phi (longitudinal e y)) :=
    mul_nonneg hP (div_nonneg (phi_pos _).le (phi_pos _).le)
  have hc : ENNReal.ofReal (noiseLikelihood y).toReal = noiseLikelihood y :=
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
  simpa only [relativeOverlap, hc] using
    ofReal_overlap_scale (likelihood_toReal_pos y) hb

private theorem scalar_relative_integral {P : ℝ} (hP : 0 ≤ P) (H Y b : ℝ) :
    (∫⁻ s in Icc (Y - b) (Y + b), ENNReal.ofReal (relativeOverlap P H s) ∂gaussianReal 0 1) =
      scalarOverlapOn P H Y b := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0),
    ← lintegral_indicator measurableSet_Icc,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      ((relativeOverlap_measurable P H).ennreal_ofReal.indicator measurableSet_Icc),
    scalarOverlapOn, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  simp only [Pi.mul_apply]
  by_cases hs : s ∈ Icc (Y - b) (Y + b)
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    have hb : 0 ≤ P * (phi (s - H) / phi s) :=
      mul_nonneg hP (div_nonneg (phi_pos _).le (phi_pos _).le)
    rw [gaussianPDF, show P * phi (s - H) = phi s * (P * (phi (s - H) / phi s)) by
      field_simp [(phi_pos s).ne']]
    exact (ofReal_overlap_scale (phi_pos s) hb).symm
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]

private theorem mem_crossoverWindow_iff (e y : Signal d) (Y b r : ℝ) :
    y ∈ crossoverWindow e Y b r ↔
      longitudinal e y ∈ Icc (Y - b) (Y + b) ∧ transverse e y ∈ Metric.closedBall 0 r := by
  rw [Metric.mem_closedBall, dist_zero_right]
  change (|longitudinal e y - Y| ≤ b ∧ ‖transverse e y‖ ≤ r) ↔ _
  simp only [abs_le, mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hperp⟩
    exact ⟨⟨by linarith only [hlo], by linarith only [hhi]⟩, hperp⟩
  · rintro ⟨⟨hlo, hhi⟩, hperp⟩
    exact ⟨⟨by linarith only [hlo], by linarith only [hhi]⟩, hperp⟩

/-- The actual multidimensional overlap equals the scalar overlap times the
Gaussian probability of the transverse window. -/
theorem modeOverlapOn_eq_scalarOverlapOn {e : Signal d} (he : ‖e‖ = 1) {P : ℝ} (hP : 0 ≤ P)
    (H Y b r : ℝ) :
    modeOverlapOn P (H • e) (crossoverWindow e Y b r) =
      perpendicularMass e r * scalarOverlapOn P H Y b := by
  classical
  let W := crossoverWindow e Y b r
  let I := Icc (Y - b) (Y + b)
  let B : Set (Signal d) := Metric.closedBall 0 r
  let f := I.indicator (fun s => ENNReal.ofReal (relativeOverlap P H s))
  let g := B.indicator (fun _ => (1 : ℝ≥0∞))
  let F : ℝ × Signal d → ℝ≥0∞ := fun z => f z.1 * g z.2
  let μ := sourceLaw d 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hf : Measurable f := (relativeOverlap_measurable P H).ennreal_ofReal.indicator measurableSet_Icc
  have hg : Measurable g := measurable_const.indicator hB
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hpair : Measurable (fun y => (longitudinal e y, transverse e y)) :=
    (longitudinal_measurable e).prodMk (transverse_measurable e)
  have hp := (longitudinal_transverse_indep he).map_prod_eq_prod_map_map
    (longitudinal_measurable e).aemeasurable (transverse_measurable e).aemeasurable
  have hgint : (∫⁻ v, g v ∂μ.map (transverse e)) = perpendicularMass e r := by
    dsimp only [g]
    rw [lintegral_indicator_const hB, one_mul, Measure.map_apply (transverse_measurable e) hB]
    unfold perpendicularMass B
    congr 1
    ext y
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
  have hfint : (∫⁻ s, f s ∂gaussianReal 0 1) = scalarOverlapOn P H Y b := by
    dsimp only [f]
    rw [lintegral_indicator measurableSet_Icc]
    exact scalar_relative_integral hP H Y b
  unfold modeOverlapOn
  rw [← lintegral_indicator (crossoverWindow_measurable e Y b r)]
  calc
    _ = ∫⁻ y, noiseLikelihood y * F (longitudinal e y, transverse e y) := by
      refine lintegral_congr fun y => ?_
      have hmem : y ∈ W ↔ longitudinal e y ∈ I ∧ transverse e y ∈ B :=
        mem_crossoverWindow_iff e y Y b r
      change W.indicator _ y = noiseLikelihood y * (f (longitudinal e y) * g (transverse e y))
      by_cases hy : y ∈ W
      · obtain ⟨hi, hb⟩ := hmem.mp hy
        dsimp only [f, g]
        rw [indicator_of_mem hy, indicator_of_mem hi, indicator_of_mem hb, mul_one]
        exact physical_overlap_density he hP H y
      · rw [indicator_of_notMem hy]
        by_cases hi : longitudinal e y ∈ I
        · have hb : transverse e y ∉ B := fun hb => hy (hmem.mpr ⟨hi, hb⟩)
          dsimp only [g]
          rw [indicator_of_notMem hb, mul_zero, mul_zero]
        · dsimp only [f]
          rw [indicator_of_notMem hi, zero_mul, mul_zero]
    _ = ∫⁻ y, F (longitudinal e y, transverse e y) ∂μ :=
      (physical_noise_test (hF.comp hpair)).symm
    _ = ∫⁻ z, F z ∂(gaussianReal 0 1).prod (μ.map (transverse e)) := by
      rw [← lintegral_map hF hpair, hp, longitudinal_law he]
    _ = _ := by
      unfold F
      rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable, hgint, hfint, mul_comm]

/-- Convert the finite scalar window integral to its nonnegative integral. -/
theorem scalarOverlapOn_eq_ofReal_integral {P : ℝ} (hP : 0 ≤ P) (H Y b : ℝ) :
    scalarOverlapOn P H Y b =
      ENNReal.ofReal (∫ s in Icc (Y - b) (Y + b), overlapFactor (phi s) (P * phi (s - H))) := by
  have hφ := continuous_phi
  have hShift : Continuous (fun s => phi (s - H)) := hφ.comp (continuous_id.sub continuous_const)
  have h := continuous_overlap hφ (continuous_const.mul hShift) fun s =>
    add_pos_of_pos_of_nonneg (phi_pos s) (mul_nonneg hP (phi_pos _).le)
  symm
  refine ofReal_integral_eq_lintegral_ofReal h.integrableOn_Icc (ae_of_all _ fun s => ?_)
  unfold overlapFactor
  have ha := (phi_pos s).le
  have hb := mul_nonneg hP (phi_pos (s - H)).le
  exact div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)
#print axioms likelihood_ratio_longitudinal
#print axioms modeOverlapOn_eq_scalarOverlapOn

end
end Journal.WindowProjection
