import Threshold.Profiles
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Journal.Gaussian

open MeasureTheory Filter Set Threshold
open scoped Topology

noncomputable def excessKernel (A R u : ℝ) := phi (A + u / R) / phi A

theorem excessKernel_eq {R : ℝ} (hR : 0 < R) (A u : ℝ) :
    excessKernel A R u = Real.exp (-(A / R) * u - (u / R) ^ 2 / 2) := by
  rw [excessKernel, phi_ratio]
  congr 1
  field_simp
  ring

theorem excessKernel_limit {A : ℝ → ℝ} {b : ℝ}
    (h : Tendsto (fun R => A R / R) atTop (𝓝 b)) (u : ℝ) :
    Tendsto (fun R => excessKernel (A R) R u) atTop (𝓝 (Real.exp (-b * u))) := by
  have hz : Tendsto (fun R : ℝ => (u / R) ^ 2 / 2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := u)).div_atTop tendsto_id).pow 2).div_const (2 : ℝ)
  have ht := (Real.continuous_exp.tendsto _).comp ((h.neg.mul_const u).sub hz)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (excessKernel_eq hR _ _).symm

/-- Simultaneous scaling limit for any measurable excess test with
an integrable exponential envelope. -/
theorem excess_integral_limit {A : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun R => A R / R) atTop (𝓝 b)) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : IntegrableOn (fun u => Real.exp (-(b/2) * u) * |g u|) (Ioi 0)) :
    Tendsto (fun R => ∫ u in Ioi 0, excessKernel (A R) R u * g u) atTop
      (𝓝 (∫ u in Ioi 0, Real.exp (-b * u) * g u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-(b/2) * u) * |g u|)
  · filter_upwards with R
    apply Measurable.aestronglyMeasurable
    have hp := ProbabilityTheory.measurable_gaussianPDFReal 0 1
    exact ((hp.comp (by fun_prop : Measurable (fun u : ℝ => A R + u / R))).div
      measurable_const).mul hg
  · filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (Ioi_mem_nhds (half_lt_self hb))]
      with R hR hlarge
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_mul, excessKernel_eq hR, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (sub_le_self _ (by positivity)).trans <|
      mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hlarge)) hpos.le
  · exact hi
  · exact ae_of_all _ fun u => (excessKernel_limit h u).mul_const _

theorem excess_mass_limit {A : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun R => A R / R) atTop (𝓝 b)) :
    Tendsto (fun R => ∫ u in Ioi 0, excessKernel (A R) R u) atTop (𝓝 (1 / b)) := by
  have hh := excess_integral_limit hb h (g := fun _ => (1 : ℝ)) measurable_const (by
    simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hb)) 0)
  simp only [mul_one, integral_exp_mul_Ioi (neg_lt_zero.mpr hb), mul_zero, Real.exp_zero,
    neg_div_neg_eq] at hh
  exact hh

theorem excess_first_limit {A : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun R => A R / R) atTop (𝓝 b)) :
    Tendsto (fun R => ∫ u in Ioi 0, excessKernel (A R) R u * u) atTop (𝓝 ((1 / b) ^ 2)) := by
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-(b/2) * u) * |u|) (Ioi 0) := by
    have hi' : IntegrableOn (fun u : ℝ => u * Real.exp (-(b/2) * u)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (half_pos hb)
    apply hi'.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp only
    rw [abs_of_pos (show 0 < u from hu), mul_comm]
  have hh := excess_integral_limit hb h (g := id) measurable_id hi
  have hg : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hf := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hb
  rw [hg, mul_one] at hf
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, ← neg_mul] at hf
  simp only [id_eq] at hh
  rw [← hf]
  simpa only [mul_comm] using hh

end Journal.Gaussian

