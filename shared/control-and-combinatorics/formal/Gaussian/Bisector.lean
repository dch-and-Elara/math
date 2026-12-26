import Gaussian.CriticalMiss
import Gaussian.RadiusMiss

namespace Journal.Gaussian

open Threshold MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {e f : Signal d} {σ : ℝ}

theorem bisector_projection {h : ℝ} (hh : 0 < h) (hef : e ≠ f) (x : Signal d)
    (hc : dist (h • e + x) (h • f) ≤ dist (h • e + x) (h • e)) :
    h * ‖f-e‖ / 2 ≤ projection 1 (‖f-e‖⁻¹ • (f-e)) x := by
  have hp : 0 < ‖f-e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hef.symm)
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
    show h • e + x - h • f = -(h • (f-e) - x) by rw [smul_sub]; abel, norm_neg] at hc
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hh,real_inner_smul_left,mul_pow] at h1
  rw [projection,div_one,real_inner_smul_left,← div_eq_inv_mul, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hh
  linarith

theorem skipped_pair_limit (hs : 1/2 < σ) (z : ℝ)
    (hd : 2 ≤ dist (signalRadius σ • e) (signalRadius σ • f)) :
    Tendsto (fun R => R^2 * (sourceLaw d 1).real {x |
      dist (height σ R z • e + x) (height σ R z • f) ≤
      dist (height σ R z • e + x) (height σ R z • e)} / tariff R) atTop (𝓝 0) := by
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  have hef : e ≠ f := by
    rintro rfl
    simp at hd
    <;> linarith
  rw [dist_comm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hd
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hef.symm)
  have hu : ‖‖f-e‖⁻¹ • (f-e)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  refine squeeze_zero' ?_ ?_ (critical_miss_limit hs z hu)
  · filter_upwards with R
    exact div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) (Real.exp_pos _).le
  filter_upwards [(plateau_height_limit σ z).eventually (Ioi_mem_nhds ha),
    eventually_gt_atTop (0:ℝ)] with R hR hR'
  have hh : 0 < height σ R z := (div_pos_iff_of_pos_right hR').mp hR
  apply div_le_div_of_nonneg_right _ (show 0 ≤ tariff R from (Real.exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  refine le_trans ?_ (bisector_projection hh hef x hx)
  rw [skipCut,div_le_div_iff₀ ha (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul_of_nonneg_left hd hh.le]

theorem finite_miss_union {ι : Type*} {s : Finset ι} (A : ι → ℝ → Set (Signal d))
    (B : ℝ → Set (Signal d)) (hsub : ∀ᶠ R in atTop, B R ⊆ ⋃ j ∈ s, A j R)
    (h : ∀ j ∈ s, Tendsto (fun R => R^2 * (sourceLaw d 1).real (A j R) / tariff R)
        atTop (𝓝 0)) :
    Tendsto (fun R => R^2 * (sourceLaw d 1).real (B R) / tariff R) atTop (𝓝 0) := by
  have hsum : Tendsto (fun R => ∑ j ∈ s, R^2 * (sourceLaw d 1).real (A j R) / tariff R)
      atTop (𝓝 0) := by simpa using tendsto_finsetSum s h
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards with R
    exact div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) (Real.exp_pos _).le
  filter_upwards [hsub] with R hR
  rw [← Finset.sum_div,← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (show 0 ≤ tariff R from (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left ((measureReal_mono hR (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le s (fun j => A j R))) (sq_nonneg _)

#print axioms skipped_pair_limit
#print axioms finite_miss_union
end Journal.Gaussian

