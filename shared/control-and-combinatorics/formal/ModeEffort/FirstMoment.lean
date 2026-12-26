import Gaussian.ProjectedSource
import Threshold.Effort

namespace Journal.ModeEffort

open Journal.Gaussian Journal.Gaussian.Threshold
open MeasureTheory ProbabilityTheory Set

noncomputable section

variable {d : ℕ}

/-- The longitudinal coordinate after centering at the rare source level and
magnifying by the observation scale. -/
def longitudinal (σ R : ℝ) (e x : Signal d) : ℝ :=
  R * (projection σ e x - sourceLevel σ R)

theorem longitudinal_integrable {σ : ℝ} (hσ : 0 < σ) (R : ℝ)
    {e : Signal d} (he : ‖e‖ = 1) :
    Integrable (longitudinal σ R e) (sourceLaw d σ) := by
  have h : Integrable (projection σ e) (sourceLaw d σ) :=
    (unit_projection_law hσ he).integrable_comp_of_integrable IsGaussian.integrable_id
  exact (h.sub (integrable_const _)).const_mul R

/-- The positive excess at any scalar cut is bounded by the integral of
the exponential envelope on the right of the cut. -/
theorem normalized_positiveExcess_le {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hb : 0 < sourceLevel σ R / R) {e : Signal d} (he : ‖e‖ = 1) (r : ℝ) :
    (∫ x, max (longitudinal σ R e x - r) 0 ∂sourceLaw d σ) / sourceMass σ R ≤
      Real.exp (-(sourceLevel σ R / R) * r) / (sourceLevel σ R / R) ^ 2 := by
  let U := sourceLevel σ R
  let b := U / R
  let g := fun x : ℝ => max (x - r) 0
  let f := fun x : ℝ => phi (U + x / R) * (x - r)
  let F := fun x : ℝ => (x - r) * Real.exp (-b * x)
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have hg : Measurable g := by unfold g; fun_prop
  have hφ : Continuous phi := by
    rw [show phi = fun x => phi 0 * Real.exp (-x ^ 2 / 2) from funext phi_eq]
    fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have htail := exponential_excess hb r
  have hF : IntegrableOn (fun x => phi U * F x) (Ioi r) := htail.1.const_mul _
  have hle (x : ℝ) (hx : x ∈ Ioi r) : f x ≤ phi U * F x := by
    have hp : phi (U + x / R) ≤ phi U * Real.exp (-b * x) := by
      have h := (div_le_iff₀ (phi_pos U)).mp (sourceDensity_le (σ := σ) hR x)
      simpa only [mul_comm] using h
    calc
      f x ≤ (phi U * Real.exp (-b * x)) * (x - r) :=
        mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (le_of_lt hx))
      _ = _ := by unfold F; ring
  have hfi : IntegrableOn f (Ioi r) := by
    refine hF.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnonneg : 0 ≤ f x :=
      mul_nonneg (phi_pos _).le (sub_nonneg.mpr (le_of_lt hx))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle x hx
  have hfint := setIntegral_mono_on hfi hF measurableSet_Ioi hle
  rw [integral_const_mul, htail.2] at hfint
  change (∫ x, g (R * (projection σ e x - U)) ∂sourceLaw d σ) / sourceMass σ R ≤ _
  rw [projected_shift_integral hσ he hR U hg]
  have hind (x : ℝ) : phi (U + x / R) * g x = (Ioi r).indicator f x := by
    by_cases hx : x ∈ Ioi r
    · rw [indicator_of_mem hx]
      exact congrArg (phi (U + x / R) * ·) (max_eq_left (sub_nonneg.mpr (le_of_lt hx)))
    · rw [indicator_of_notMem hx]
      have hxr : x - r ≤ 0 := sub_nonpos.mpr (le_of_not_gt hx)
      simp [g, max_eq_right hxr]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Ioi]
  calc
    _ ≤ (phi U * (Real.exp (-b * r) / b ^ 2)) / R / sourceMass σ R :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hfint hR.le) hP.le
    _ = _ := by
      change (phi U * (Real.exp (-b * r) / b ^ 2)) / R / (phi U / R) = _
      rw [div_div_div_cancel_right₀ hR.ne', mul_div_cancel_left₀ _ (phi_pos U).ne']

/-- The right-tail fill bound for the physical Gaussian source restricted to
an arbitrary measurable event of mass (mP). An event of mass zero has zero
first moment. -/
theorem source_firstMoment_le {σ R m : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hb : 0 < sourceLevel σ R / R) {e : Signal d} (he : ‖e‖ = 1)
    {S : Set (Signal d)} (hS : MeasurableSet S)
    (hmass : (sourceLaw d σ).real S = m * sourceMass σ R) :
    (∫ x in S, longitudinal σ R e x ∂sourceLaw d σ) / sourceMass σ R ≤
      m * (1 - Real.log ((sourceLevel σ R / R) * m)) / (sourceLevel σ R / R) := by
  let μ := sourceLaw d σ
  let P := sourceMass σ R
  let b := sourceLevel σ R / R
  let u := longitudinal σ R e
  have hP : 0 < P := div_pos (phi_pos _) hR
  have hm : 0 ≤ m := by
    by_contra! h
    have hneg : m * P < 0 := mul_neg_of_neg_of_pos h hP
    linarith only [hneg, hmass, measureReal_nonneg (μ := μ) (s := S)]
  rcases hm.eq_or_lt with hzero | hm
  · have hmass_zero : μ.real S = 0 := hmass.trans (by rw [← hzero, zero_mul])
    have hnull : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hmass_zero
    change (∫ x in S, u x ∂μ) / P ≤ m * (1 - Real.log (b * m)) / b
    rw [setIntegral_measure_zero u hnull, ← hzero]
    simp
  have hbn : b ≠ 0 := hb.ne'
  let r := -Real.log (b * m) / b
  have hu := longitudinal_integrable hσ R he
  have hshift : Integrable (fun x => max (u x - r) 0) μ :=
    (hu.sub (integrable_const r)).sup (integrable_const 0)
  have hcmp :
      (∫ x in S, u x ∂μ) - r * μ.real S ≤ ∫ x, max (u x - r) 0 ∂μ := by
    calc
      _ = ∫ x in S, u x - r ∂μ := by
        rw [integral_sub hu.restrict (integrable_const r), setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, max (u x - r) 0 ∂μ :=
        setIntegral_mono_on (hu.restrict.sub (integrable_const r)) hshift.restrict hS fun _ _ => le_max_left _ _
      _ ≤ _ := setIntegral_le_integral hshift (ae_of_all _ fun _ => le_max_right _ _)
  have hnormal :
      (∫ x in S, u x ∂μ) / P - r * m ≤ (∫ x, max (u x - r) 0 ∂μ) / P := by
    have h := div_le_div_of_nonneg_right hcmp hP.le
    rw [sub_div, hmass, show r * (m * P) / P = r * m by field_simp [hP.ne']] at h
    exact h
  have hcut : -b * r = Real.log (b * m) := by unfold r; field_simp [hbn]
  have htail := normalized_positiveExcess_le hσ hR hb he r
  change (∫ x, max (u x - r) 0 ∂μ) / P ≤ Real.exp (-b * r) / b ^ 2 at htail
  change (∫ x in S, u x ∂μ) / P ≤ m * (1 - Real.log (b * m)) / b
  calc
    _ ≤ r * m + Real.exp (-b * r) / b ^ 2 := by linarith only [hnormal, htail]
    _ = _ := by
      rw [hcut, Real.exp_log (mul_pos hb hm)]
      unfold r b
      field_simp [hR.ne', (ne_of_gt (show 0 < sourceLevel σ R from
        (div_pos_iff_of_pos_right hR).mp hb))]
      ring

#print axioms normalized_positiveExcess_le
#print axioms source_firstMoment_le

end
end Journal.ModeEffort
