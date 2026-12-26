import Gaussian.RareRate
import Gaussian.SourceMoment

namespace Journal.Gaussian
open Filter MeasureTheory Threshold
open scoped Topology

variable {d : ℕ} {σ : ℝ}

/-- An exponentially damped residual absorbs the cost of very large sources.
The factor k may represent either trimming or the affine sender correction. -/
theorem scaled_source_moment_zero (A : ℝ → Set (Signal d)) {k : ℝ → ℝ}
    (hk : ∀ᶠ R in atTop, 0 ≤ k R ∧ k R ≤ 1)
    (ha : Tendsto (fun R => k R * R ^ 2 * ((sourceLaw d σ).real (A R) / sourceMass σ R))
      atTop (𝓝 0)) :
    Tendsto (fun R => k R * ((∫ x in A R, ‖x‖ ^ 2 ∂sourceLaw d σ) / sourceMass σ R))
      atTop (𝓝 0) := by
  let D := (rareSlope σ)^2 / 2 + 1
  obtain ⟨B,hB,C,hC,H⟩ := source_square_event d σ (show 0 < D by unfold D; positivity)
  have hD : rareSlope σ^2 / 2 < D := by unfold D; linarith
  have hz := (ha.const_mul B).add ((exp_ratio_zero hD).const_mul C)
  simp only [mul_zero,add_zero] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [hk,eventually_gt_atTop (0 : ℝ)] with R hR hP
    exact mul_nonneg hR.1 (div_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (sourceMass_pos σ hP).le)
  · filter_upwards [hk,eventually_gt_atTop (0 : ℝ)] with R hR hP
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (H R (A R)) (sourceMass_pos σ hP).le) hR.1
    refine h.trans ?_
    have h' := mul_le_of_le_one_left (div_nonneg (mul_nonneg hC
      (Real.exp_pos (-D * R ^ 2)).le) (sourceMass_pos σ hP).le) hR.2
    rw [add_div, mul_add]
    exact add_le_add (le_of_eq (by ring)) (h'.trans_eq (by ring))

theorem negligible_source_moment (A : ℝ → Set (Signal d))
    (ha : Tendsto (fun R => R ^ 2 * ((sourceLaw d σ).real (A R) / sourceMass σ R))
      atTop (𝓝 0)) :
    Tendsto (fun R => (∫ x in A R, ‖x‖ ^ 2 ∂sourceLaw d σ) / sourceMass σ R)
      atTop (𝓝 0) := by
  simpa using scaled_source_moment_zero (σ := σ) (k := fun _ => 1) A
    (Eventually.of_forall (fun _ => ⟨zero_le_one, le_rfl⟩)) (by simpa using ha)

theorem affine_source_moment (A : ℝ → Set (Signal d)) {m : ℝ}
    (ha : Tendsto (fun R => (sourceLaw d σ).real (A R) / sourceMass σ R) atTop (𝓝 m)) :
    Tendsto (fun R => tariff R * ((∫ x in A R, ‖x‖ ^ 2 ∂sourceLaw d σ) / sourceMass σ R))
      atTop (𝓝 0) := by
  apply scaled_source_moment_zero
  · filter_upwards with R
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])⟩
  · have ht : Tendsto (fun R => tariff R * R ^ 2) atTop (𝓝 0) := by
      apply (sq_exp_zero (by norm_num : (0 : ℝ) < 1/2)).congr
      intro R
      rw [tariff, mul_comm (R^2), show -(1/2 : ℝ) * R ^ 2 = -R ^ 2 / 2 by ring]
    simpa only [zero_mul] using ht.mul ha

#print axioms affine_source_moment
end Journal.Gaussian

