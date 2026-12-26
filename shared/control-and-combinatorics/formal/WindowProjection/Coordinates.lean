import Gaussian.ProjectedSource
import Threshold.Profiles
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Measure.Continuity

namespace Journal.WindowProjection

open Journal.Gaussian Journal.Gaussian.Threshold
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ProbabilityTheory Topology ENNReal

noncomputable section

variable {d : ℕ}

def longitudinal (e y : Signal d) : ℝ := ⟪e, y⟫

def transverse (e y : Signal d) : Signal d := y - longitudinal e y • e

theorem longitudinal_measurable (e : Signal d) : Measurable (longitudinal e) := by
  unfold longitudinal
  fun_prop

theorem transverse_measurable (e : Signal d) : Measurable (transverse e) := by
  exact measurable_id.sub ((longitudinal_measurable e).smul measurable_const)

theorem longitudinal_law {e : Signal d} (he : ‖e‖ = 1) :
    (sourceLaw d 1).map (longitudinal e) = gaussianReal 0 1 := by
  rw [show longitudinal e = projection 1 e by funext y; simp [longitudinal, projection]]
  exact (unit_projection_law zero_lt_one he).map_eq

/-- A unit Gaussian's component along a unit vector is independent of its
orthogonal residual. -/
theorem longitudinal_transverse_indep {e : Signal d} (he : ‖e‖ = 1) :
    IndepFun (longitudinal e) (transverse e) (sourceLaw d 1) := by
  let L : Signal d →L[ℝ] ℝ := (innerSL ℝ) e
  let T : Signal d →L[ℝ] Signal d := ContinuousLinearMap.id ℝ _ - L.smulRight e

  have hs : sourceLaw d 1 = stdGaussian (Signal d) := by simp [sourceLaw, Measure.map_id']
  rw [hs]
  have hpair : HasGaussianLaw (fun y => (longitudinal e y, transverse e y)) (stdGaussian (Signal d)) := by
    convert (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Signal d))).map (L.prod T) using 1
    rfl
  apply hpair.indepFun_of_covariance_inner
  intro a b
  have h₁ : (fun y : Signal d => ⟪a, longitudinal e y⟫) = fun y => ⟪a • e, y⟫ := by
    funext y
    rw [real_inner_smul_left]
    simp [longitudinal, mul_comm]
  have h₂ : (fun y : Signal d => ⟪b, transverse e y⟫) =
      fun y => ⟪b - ⟪b, e⟫ • e, y⟫ := by
    funext y
    simp only [longitudinal, transverse, inner_sub_right, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, mul_comm]
  rw [h₁, h₂, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply ℝ, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one, real_inner_comm e b, sub_self, mul_zero]

theorem transverse_norm_le {e : Signal d} (he : ‖e‖ = 1) (y : Signal d) :
    ‖transverse e y‖ ≤ ‖y‖ := by
  have h : ‖transverse e y‖ ^ 2 = ‖y‖ ^ 2 - longitudinal e y ^ 2 := by
    rw [transverse, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm e y]
    unfold longitudinal
    ring
  nlinarith only [h, sq_nonneg (longitudinal e y), norm_nonneg (transverse e y), norm_nonneg y]

/-- Probability of the transverse ball under the standard physical Gaussian. -/
def perpendicularMass (e : Signal d) (r : ℝ) : ℝ≥0∞ :=
  sourceLaw d 1 {y | ‖transverse e y‖ ≤ r}

theorem perpendicularMass_le_one (e : Signal d) (r : ℝ) : perpendicularMass e r ≤ 1 :=
  prob_le_one

private theorem gaussian_ball_tendsto_one (d : ℕ) :
    Tendsto (fun r : ℝ => sourceLaw d 1 (Metric.closedBall (0 : Signal d) r)) atTop (𝓝 1) := by
  have hu : (⋃ r : ℝ, Metric.closedBall (0 : Signal d) r) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨dist x 0, Metric.mem_closedBall.mpr le_rfl⟩
  simpa only [Function.comp_def, hu, measure_univ] using
    tendsto_measure_iUnion_atTop (μ := sourceLaw d 1)
      (s := fun r : ℝ => Metric.closedBall (0 : Signal d) r)
      (fun _ _ hab => Metric.closedBall_subset_closedBall hab)

/-- Convergence of the transverse mass is uniform in the unit direction.
The direction can vary along the filter. -/
theorem perpendicularMass_tendsto_one {ι : Type*} {l : Filter ι}
    {e : ι → Signal d} {r : ι → ℝ} (he : ∀ᶠ i in l, ‖e i‖ = 1)
    (hr : Tendsto r l atTop) : Tendsto (fun i => perpendicularMass (e i) (r i)) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((gaussian_ball_tendsto_one d).comp hr) tendsto_const_nhds ?_ ?_
  · filter_upwards [he] with i hi
    apply measure_mono
    intro y hy
    have hy' : ‖y‖ ≤ r i := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact (transverse_norm_le hi y).trans hy'
  · exact Eventually.of_forall fun i => perpendicularMass_le_one (e i) (r i)

theorem perpendicularMass_cheapLimit {e : ℝ → Signal d} (he : ∀ᶠ t in cheapLimit, ‖e t‖ = 1) :
    Tendsto (fun t => perpendicularMass (e t) (Real.log (observationScale t))) cheapLimit (𝓝 1) :=
  perpendicularMass_tendsto_one he (Real.tendsto_log_atTop.comp observationScale_tendsto)

#print axioms longitudinal_transverse_indep
#print axioms perpendicularMass_cheapLimit

end
end Journal.WindowProjection
