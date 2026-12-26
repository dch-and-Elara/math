import Gaussian.Plateau
import Gaussian.RareRate

namespace Journal.Gaussian
open Threshold MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {σ : ℝ} {d : ℕ}

/-- The critical noise threshold for an incompatible pair at limiting
distance two. It includes the logarithmic correction to the height. -/
noncomputable def skipCut (σ z R : ℝ) := height σ R z / signalRadius σ

theorem skipCut_eq (hs : 1/2 < σ) (z R : ℝ) :
    skipCut σ z R = R + (Real.log R + (Real.log R + z) / signalRadius σ) / R := by
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  by_cases hR : R = 0
  · simp [skipCut,height,sourceLevel,hR]
  unfold skipCut height sourceLevel
  rw [mul_add, ← mul_assoc, ← mul_div_assoc, ← mul_assoc (2 * σ),sourceSlope_height,
    sourceShift_height hs]
  field_simp
  ring

theorem skipCut_ratio (hs : 1/2 < σ) (z : ℝ) :
    Tendsto (fun R => skipCut σ z R / R) atTop (𝓝 1) := by
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  have h := (plateau_height_limit σ z).div_const (signalRadius σ)
  rw [div_self ha.ne'] at h
  apply h.congr
  intro R
  exact div_right_comm _ _ _

theorem boundary_density_vanishes (hs : 1/2 < σ) (z : ℝ) :
    Tendsto (fun R => R * phi (skipCut σ z R) / tariff R) atTop (𝓝 0) := by
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  have hl : Tendsto (fun R => (Real.log R + z) / signalRadius σ) atTop atTop :=
    Filter.Tendsto.atTop_div_const ha (tendsto_atTop.2 (fun b => by
      filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b - z))] with R hR
      change b - z ≤ Real.log R at hR
      change b ≤ Real.log R + z
      linarith))
  have hz := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl).const_mul (phi 0)
  rw [mul_zero] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_nonneg (mul_nonneg hR.le (phi_pos _).le) (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    let L := (Real.log R + z) / signalRadius σ
    change R * phi (skipCut σ z R) / tariff R ≤ phi 0 * Real.exp (-L)
    rw [phi_eq (skipCut σ z R),tariff, mul_left_comm, mul_div_assoc,
      ← Real.exp_log hR, ← Real.exp_add, ← Real.exp_sub, Real.exp_log hR]
    apply mul_le_mul_of_nonneg_left _ (phi_pos _).le
    apply Real.exp_le_exp.mpr
    have hh : skipCut σ z R * R = R ^ 2 + Real.log R + L := by
      rw [skipCut_eq hs,add_mul,div_mul_cancel₀ _ hR.ne']
      unfold L
      ring
    nlinarith [sq_nonneg (skipCut σ z R - R)]

theorem unit_projection_tail_integral {e : Signal d} (he : ‖e‖ = 1) (A : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (sourceLaw d 1).real {x | A ≤ projection 1 e x} =
      (phi A * (∫ u in Ioi 0, excessKernel A R u)) / R := by
  have hp := unit_projection_law zero_lt_one he
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have heq : (sourceLaw d 1).real {x | A ≤ projection 1 e x} =
      (sourceLaw d 1).real {x | A < projection 1 e x} := by
    change (sourceLaw d 1 (projection 1 e ⁻¹' Ici A)).toReal =
      (sourceLaw d 1 (projection 1 e ⁻¹' Ioi A)).toReal
    rw [← Measure.map_apply hp.measurable measurableSet_Ici,
      ← Measure.map_apply hp.measurable measurableSet_Ioi, hp.map_eq, measure_congr Ioi_ae_eq_Ici]
  have h := projected_tail_integral zero_lt_one he hR A (g := fun _ => (1 : ℝ)) measurable_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [heq,h, ← integral_const_mul]
  simp only [excessKernel,mul_div_cancel₀ _ (phi_pos A).ne', phi]

theorem critical_miss_limit (hs : 1/2 < σ) (z : ℝ) {e : Signal d} (he : ‖e‖ = 1) :
    Tendsto (fun R => R^2 * (sourceLaw d 1).real {x | skipCut σ z R ≤ projection 1 e x}
      / tariff R) atTop (𝓝 0) := by
  have h := (boundary_density_vanishes hs z).mul (excess_mass_limit zero_lt_one (skipCut_ratio hs z))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [unit_projection_tail_integral he _ hR]
  have hT : 0 < tariff R := Real.exp_pos _
  field_simp

#print axioms critical_miss_limit
end Journal.Gaussian

