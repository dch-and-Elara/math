import Gaussian.RareRate
import Gaussian.SourceMoment

namespace Journal.Gaussian
open Threshold MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

private theorem halfspace_cover (d : ℕ) {r k : ℝ} (hk : 1 < k) (hr : k < r) :
    ∃ S : Finset (Metric.sphere (0 : Signal d) 1), ∀ R > (0:ℝ),
      {x : Signal d | r * R ≤ ‖x‖} ⊆
        ⋃ w ∈ S, {x | k * R ≤ projection 1 (w : Signal d) x} := by
  let U := fun w : Metric.sphere (0 : Signal d) 1 => {x | k < r * ⟪(w : Signal d),x⟫}
  have ho : ∀ w, IsOpen (U w) := fun w =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_const.inner continuous_id))
  have hu : Metric.sphere (0 : Signal d) 1 ⊆ ⋃ w, U w := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change k < r * ⟪x,x⟫
    rw [Metric.mem_sphere,dist_zero_right] at hx
    simpa only [real_inner_self_eq_norm_sq,hx,one_pow,mul_one] using hr
  obtain ⟨S,hS⟩ := (isCompact_sphere (0 : Signal d) 1).elim_finite_subcover U ho hu
  refine ⟨S,fun R hR x hx => ?_⟩
  change r * R ≤ ‖x‖ at hx
  have hp : 0 < ‖x‖ := (mul_pos (show 0 < r by linarith) hR).trans_le hx
  have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Signal d) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  obtain ⟨w,hw,hw'⟩ := mem_iUnion₂.mp (hS hunit)
  refine mem_iUnion₂.mpr ⟨w,hw,?_⟩
  change k < r * ⟪(w : Signal d),‖x‖⁻¹ • x⟫ at hw'
  rw [real_inner_smul_right, ← div_eq_inv_mul, ← mul_div_assoc, lt_div_iff₀ hp] at hw'
  change k * R ≤ projection 1 (w : Signal d) x
  rw [projection,div_one]
  apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ k)]

theorem radial_miss_limit (d : ℕ) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun R => R^2 * (sourceLaw d 1).real {x | r*R ≤ ‖x‖} / tariff R)
      atTop (𝓝 0) := by
  obtain ⟨k,hk,hkr⟩ := exists_between hr
  obtain ⟨S,hS⟩ := halfspace_cover d hk hkr
  have hz := (sq_exp_zero (show 0 < (k^2-1)/2 by nlinarith)).const_mul (S.card : ℝ)
  rw [mul_zero] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards with R
    exact div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) (Real.exp_pos _).le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hU : (sourceLaw d 1).real {x | r * R ≤ ‖x‖} ≤
      ∑ _w ∈ S, Real.exp (-(k*R)^2/2) := by
    apply (measureReal_mono (hS R hR) (measure_ne_top _ _)).trans
    refine (measureReal_biUnion_finset_le S _).trans (Finset.sum_le_sum ?_)
    intro w _
    exact projection_chernoff zero_lt_one
      (by simpa only [Metric.mem_sphere,dist_zero_right] using w.2 : ‖(w : Signal d)‖ = 1)
      (mul_pos (by linarith) hR).le
  rw [Finset.sum_const,nsmul_eq_mul] at hU
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
    (show 0 ≤ tariff R from (Real.exp_pos _).le)).trans_eq ?_
  rw [tariff,mul_div_assoc,mul_div_assoc,← Real.exp_sub,
    show -(k * R)^2 / 2 - -R^2/2 = -((k^2-1)/2) * R^2 by ring]
  ring

theorem negligible_noise_moment (A : ℝ → Set (Signal d))
    (ha : Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (A R) / tariff R)
      atTop (𝓝 0)) :
    Tendsto (fun R => (∫ x in A R, ‖x‖ ^ 2 ∂sourceLaw d 1) / tariff R) atTop (𝓝 0) := by
  obtain ⟨B,hB,C,hC,H⟩ := source_square_event d 1 (show (0 : ℝ) < 1 by norm_num)
  have h1 : Tendsto (fun R : ℝ => Real.exp (-(R^2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop
      (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h := (ha.const_mul B).add (h1.const_mul C)
  simp only [mul_zero,add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards with R
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le
  filter_upwards with R
  refine (div_le_div_of_nonneg_right (H R (A R)) (show 0 ≤ tariff R from (Real.exp_pos _).le)).trans_eq ?_
  rw [add_div, mul_div_assoc C, tariff, ← Real.exp_sub,
    show -(1:ℝ)*R^2 - -R^2/2 = -(R^2/2) by ring]
  ring

#print axioms radial_miss_limit
#print axioms negligible_noise_moment
end Journal.Gaussian

