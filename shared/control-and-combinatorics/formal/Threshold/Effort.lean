import Threshold.Profiles
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Journal.Gaussian.Threshold

open Filter MeasureTheory Set
open scoped Topology

/-- The positive part of the first moment above an exponential cut. -/
theorem exponential_excess {b : ℝ} (hb : 0 < b) (r : ℝ) :
    IntegrableOn (fun x : ℝ => (x - r) * Real.exp (-b * x)) (Ioi r) ∧
    (∫ x in Ioi r, (x - r) * Real.exp (-b * x)) = Real.exp (-b * r) / b ^ 2 := by
  let F := fun x : ℝ => -(x / b - r / b + 1 / b ^ 2) * Real.exp (-b * x)
  have hd (x : ℝ) : HasDerivAt F ((x - r) * Real.exp (-b * x)) x := by
    have h₁ := ((((hasDerivAt_id x).div_const b).sub_const (r / b)).add_const (1 / b ^ 2)).neg
    have h₂ := (((hasDerivAt_id x).const_mul (-b))).exp
    convert h₁.mul h₂ using 1
    · rfl
    · change (x - r) * Real.exp (-b * x) = -(1 / b) * Real.exp (-b * x) +
        -(x / b - r / b + 1 / b ^ 2) * (Real.exp (-b * x) * (-b * 1))
      field_simp
      ring
  have he : Tendsto (fun x : ℝ => Real.exp (-b * x)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
  have hm : Tendsto (fun x : ℝ => x * Real.exp (-b * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb
  have hc : Tendsto (fun x : ℝ => -(1 / b) * (x * Real.exp (-b * x)) +
      (r / b - 1 / b ^ 2) * Real.exp (-b * x)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hm.const_mul (-(1 / b))).add (he.const_mul (r / b - 1 / b ^ 2))
  have hlim : Tendsto F atTop (𝓝 0) := hc.congr fun _ => by dsimp [F]; ring
  have hnonneg : ∀ x ∈ Ioi r, 0 ≤ (x - r) * Real.exp (-b * x) :=
    fun x hx => mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) hnonneg hlim]
  simp [F, div_eq_mul_inv, mul_comm]

/-- Filling the right tail of an exponential envelope bounds every dominated first moment. -/
theorem firstMoment_le {b m : ℝ} (hb : 0 < b) (hm : 0 < m) (f : ℝ → ℝ)
    (hf : Integrable f) (hxf : Integrable fun x => x * f x)
    (hmass : ∫ x, f x = m)
    (hbound : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ Real.exp (-b * x)) :
    (∫ x, x * f x) ≤ m * (1 - Real.log (b * m)) / b := by
  let r := -Real.log (b * m) / b
  have hbr : -b * r = Real.log (b * m) := by dsimp [r]; field_simp
  let F := fun x : ℝ => (x - r) * Real.exp (-b * x)
  have hF := exponential_excess hb r
  have hleft : Integrable (fun x => (x - r) * f x) := by
    convert hxf.sub (hf.const_mul r) using 1
    ext x
    simp [sub_mul]
  have hright : Integrable ((Ioi r).indicator F) := hF.1.integrable_indicator measurableSet_Ioi
  have hcmp : (∫ x, (x - r) * f x) ≤ ∫ x, (Ioi r).indicator F x := by
    apply integral_mono_ae hleft hright
    filter_upwards [hbound] with x hx
    by_cases hh : x ∈ Ioi r
    · rw [indicator_of_mem hh]
      exact mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr (le_of_lt hh))
    · rw [indicator_of_notMem hh]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hh)) hx.1
  rw [integral_indicator measurableSet_Ioi] at hcmp
  change _ ≤ ∫ x in Ioi r, (x - r) * Real.exp (-b * x) at hcmp
  rw [hF.2, hbr, Real.exp_log (mul_pos hb hm)] at hcmp
  simp_rw [sub_mul] at hcmp
  rw [integral_sub hxf (hf.const_mul r), integral_const_mul, hmass] at hcmp
  have he : r * m + b * m / b ^ 2 = m * (1 - Real.log (b * m)) / b := by
    dsimp [r]
    field_simp
    ring
  linarith only [hcmp, he]

theorem gaussianSource_firstMoment_le {σ R m : ℝ} (hR : 0 < R)
    (hb : 0 < sourceLevel σ R / R) (hm : 0 < m) (f : ℝ → ℝ)
    (hf : Integrable f) (hxf : Integrable fun x => x * f x)
    (hmass : ∫ x, f x = m)
    (hbound : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ sourceDensity σ R x) :
    (∫ x, x * f x) ≤ m * (1 - Real.log ((sourceLevel σ R / R) * m)) / (sourceLevel σ R / R) :=
  firstMoment_le hb hm f hf hxf hmass
    (hbound.mono fun x hx => ⟨hx.1, hx.2.trans (sourceDensity_le hR x)⟩)

noncomputable def finiteEffort (σ R m z : ℝ) : ℝ :=
  (height σ R z / R) * m *
    (2 * σ / (sourceLevel σ R / R) * (1 - Real.log ((sourceLevel σ R / R) * m)) - z)

theorem gaussianSource_effort_le {σ R m z : ℝ} (hσ : 0 ≤ σ) (hR : 0 < R)
    (hb : 0 < sourceLevel σ R / R) (hm : 0 < m) (hh : 0 ≤ height σ R z) (f : ℝ → ℝ)
    (hf : Integrable f) (hxf : Integrable fun x => x * f x)
    (hmass : ∫ x, f x = m)
    (hbound : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ sourceDensity σ R x) :
    height σ R z / R * (∫ x, (2 * σ * x - z) * f x) ≤ finiteEffort σ R m z := by
  have he := gaussianSource_firstMoment_le hR hb hm f hf hxf hmass hbound
  have hm1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * σ by positivity)
  simp_rw [sub_mul, mul_assoc (2 * σ)]
  rw [integral_sub (hxf.const_mul (2 * σ)) (hf.const_mul z), integral_const_mul,
    integral_const_mul, hmass]
  unfold finiteEffort
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hh hR.le)
  calc
    _ ≤ 2 * σ * (m * (1 - Real.log ((sourceLevel σ R / R) * m)) / (sourceLevel σ R / R)) - z * m :=
      sub_le_sub_right hm1 _
    _ = _ := by ring

end Journal.Gaussian.Threshold
