import Gaussian.DoubleTrigger

namespace Journal.Gaussian
open Filter Threshold MeasureTheory ProbabilityTheory
open scoped Topology

theorem sourceMass_pos (σ : ℝ) {R : ℝ} (hR : 0 < R) :
    0 < sourceMass σ R := div_pos (phi_pos _) hR

theorem sourceMass_rate (σ : ℝ) :
    Tendsto (fun R => Real.log (sourceMass σ R) / R ^ 2) atTop (𝓝 (-(rareSlope σ)^2/2)) := by
  have h1 : Tendsto (fun R : ℝ => Real.log (phi 0) / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h2 : Tendsto (fun R : ℝ => Real.log R / R / R) atTop (𝓝 0) :=
    log_div_tendsto.div_atTop tendsto_id
  have h := (h1.sub (((sourceLevel_div_tendsto σ).pow 2).div_const 2)).sub h2
  rw [zero_sub, sub_zero, ← neg_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [sourceMass, Real.log_div (phi_pos _).ne' hR.ne', phi_eq (sourceLevel σ R),
    Real.log_mul (phi_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

theorem sourceMass_lower {σ D : ℝ} (hD : (rareSlope σ)^2/2 < D) :
    ∀ᶠ R in atTop, Real.exp (-D * R^2) ≤ sourceMass σ R := by
  have h : -D < -(rareSlope σ)^2/2 := by linarith
  filter_upwards [(sourceMass_rate σ).eventually (Ioi_mem_nhds h),
    eventually_gt_atTop (0 : ℝ)] with R hR hp
  exact ((Real.lt_log_iff_exp_lt (sourceMass_pos σ hp)).mp
    ((lt_div_iff₀ (sq_pos_of_pos hp)).mp hR)).le

theorem exp_ratio_decay {σ D : ℝ} (hD : (rareSlope σ)^2/2 < D) :
    ∃ δ > (0 : ℝ), ∀ᶠ R in atTop,
      Real.exp (-D * R^2) / sourceMass σ R ≤ Real.exp (-δ * R^2) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hD
  refine ⟨D-c, sub_pos.mpr hc', ?_⟩
  filter_upwards [sourceMass_lower hc] with R hm
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hm).trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  ring

theorem exp_ratio_zero {σ D : ℝ} (hD : (rareSlope σ)^2/2 < D) :
    Tendsto (fun R => Real.exp (-D * R^2) / sourceMass σ R) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,he⟩ := exp_ratio_decay hD
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ _ he
  · simpa only [Function.comp_def, neg_mul] using h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_nonneg (Real.exp_pos _).le (sourceMass_pos _ hR).le

theorem sq_exp_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => R ^ 2 * Real.exp (-δ * R^2)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ).comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simpa only [Function.comp_def, Real.rpow_one, neg_mul] using h

theorem trigger_overlap_decay {d : ℕ} {σ : ℝ} {e f : Signal d} (hs : 1/2 < σ)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : e ≠ f) (m n : ℝ) :
    ∃ δ > (0 : ℝ), ∀ᶠ R in atTop,
      (sourceLaw d σ).real (trigger e σ m R ∩ trigger f σ n R) / sourceMass σ R ≤
        Real.exp (-δ * R^2) := by
  obtain ⟨c,hc,H⟩ := trigger_overlap_chernoff hs he hf hef m n
  have hpos := rareSlope_pos hs
  obtain ⟨δ,hδ,h⟩ := exp_ratio_decay (show rareSlope σ ^ 2 / 2 < c ^ 2 / 2 by nlinarith)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),h,H] with R hR h1 h2
  rw [show -(c*R)^2 / 2 = -(c^2/2) * R^2 by ring] at h2
  exact (div_le_div_of_nonneg_right h2 (sourceMass_pos σ hR).le).trans h1

#print axioms trigger_overlap_decay
#print axioms sourceMass_rate
#print axioms exp_ratio_zero
end Journal.Gaussian

