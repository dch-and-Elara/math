import Gaussian.Trigger

namespace Journal.Gaussian

open Threshold MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {σ m n : ℝ} {e f : Signal d}

theorem projection_chernoff (hs : 0 < σ) (he : ‖e‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    (sourceLaw d σ).real {x | a ≤ projection σ e x} ≤ Real.exp (-a ^ 2 / 2) := by
  have hp := unit_projection_law hs he
  have hE : (sourceLaw d σ).real {x | a ≤ projection σ e x} =
      (gaussianReal 0 1).real (Ici a) := by
    unfold Measure.real
    rw [← hp.map_eq, Measure.map_apply hp.measurable measurableSet_Ici]
    rfl
  rw [hE]
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) a ha
    (integrable_exp_mul_gaussianReal a)
  rw [mgf_id_gaussianReal, ← Real.exp_add, NNReal.coe_one, zero_mul, zero_add, one_mul,
    show -a * a + a ^ 2 / 2 = -a ^ 2 / 2 by ring] at h
  exact h

theorem sum_projection_chernoff (hs : 0 < σ) (v : Signal d) {a : ℝ} (ha : 0 ≤ a) :
    (sourceLaw d σ).real {x | a * ‖v‖ < projection σ v x} ≤
      Real.exp (-a ^ 2 / 2) := by
  by_cases hv : v = 0
  · simp [hv, projection, (Real.exp_pos _).le]
  have hvp := norm_pos_iff.mpr hv
  have hh : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']
  apply le_trans _ (projection_chernoff hs hh ha)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change a * ‖v‖ < projection σ v x at hx
  change a ≤ projection σ (‖v‖⁻¹ • v) x
  rw [projection, real_inner_smul_left, mul_div_assoc, ← div_eq_inv_mul]
  exact ((lt_div_iff₀ hvp).mpr hx).le

theorem boundary_pair_gap (hs : 1/2 < σ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : e ≠ f) (m n : ℝ) :
    ∃ c > rareSlope σ, ∀ᶠ R in atTop, c * R * ‖e + f‖ <
      rareBoundary σ m R + rareBoundary σ n R := by
  have hs2 : ‖e + f‖ < 2 := by
    have hdiff := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hef))
    rw [norm_sub_sq_real, he, hf] at hdiff
    have hadd := norm_add_sq_real e f
    rw [he, hf] at hadd
    nlinarith
  have hb := rareSlope_pos hs
  have hgap : rareSlope σ * ‖e + f‖ < rareSlope σ + rareSlope σ := by
    nlinarith
  have H : Tendsto (fun c : ℝ => c * ‖e + f‖) (𝓝[>] (rareSlope σ))
      (𝓝 (rareSlope σ * ‖e + f‖)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (rareSlope σ))).and (H.eventually (Iio_mem_nhds hgap))).exists
  change rareSlope σ < c at hc
  change c * ‖e + f‖ < rareSlope σ + rareSlope σ at hc'
  refine ⟨c,hc,?_⟩
  have hh := (boundary_tendsto σ m).add (boundary_tendsto σ n)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hh.eventually (Ioi_mem_nhds hc')] with R hR h
  change c * ‖e + f‖ < rareBoundary σ m R / R + rareBoundary σ n R / R at h
  rw [← add_div, lt_div_iff₀ hR] at h
  linarith

theorem trigger_overlap_chernoff (hs : 1/2 < σ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : e ≠ f) (m n : ℝ) :
    ∃ c > rareSlope σ, ∀ᶠ R in atTop,
      (sourceLaw d σ).real (trigger e σ m R ∩ trigger f σ n R) ≤
        Real.exp (-(c * R) ^ 2 / 2) := by
  obtain ⟨c,hc,H⟩ := boundary_pair_gap hs he hf hef m n
  have hc' := lt_trans (rareSlope_pos hs) hc
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_gt_atTop (0 : ℝ)] with R h hR
  apply le_trans _ (sum_projection_chernoff (by linarith : 0 < σ) (e + f) (mul_pos hc' hR).le)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change rareBoundary σ m R < projection σ e x ∧ rareBoundary σ n R < projection σ f x at hx
  change c * R * ‖e + f‖ < projection σ (e + f) x
  unfold projection at *
  rw [inner_add_left,add_div]
  exact h.trans (add_lt_add hx.1 hx.2)

#print axioms trigger_overlap_chernoff
end Journal.Gaussian

