import Gaussian.ProjectedSource
import Mathlib.Probability.Distributions.Gaussian.Fernique

namespace Journal.Gaussian
open MeasureTheory ProbabilityTheory

theorem sourceLaw_isGaussian (d : ℕ) (σ : ℝ) : IsGaussian (sourceLaw d σ) := by
  change IsGaussian ((stdGaussian (Signal d)).map
    (σ • ContinuousLinearMap.id ℝ (Signal d) : Signal d →L[ℝ] Signal d))
  infer_instance

theorem source_square_integrable (d : ℕ) (σ : ℝ) :
    Integrable (fun x : Signal d => ‖x‖ ^ 2) (sourceLaw d σ) := by
  haveI := sourceLaw_isGaussian d σ
  exact IsGaussian.memLp_two_id.integrable_norm_pow (by decide)

private theorem split_exp_bound {a D : ℝ} (ha : 0 < a) (hD : 0 < D) (R s : ℝ) :
    s ^ 2 ≤ (2 * D / a) * R ^ 2 + ((2 / a) * Real.exp (-D * R ^ 2)) *
      Real.exp (a * s ^ 2) := by
  by_cases h : s ^ 2 ≤ (2 * D / a) * R ^ 2
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have h' : 2 * D * R ^ 2 < s ^ 2 * a := by
    rw [div_mul_eq_mul_div] at h
    exact (div_lt_iff₀ ha).mp (not_le.mp h)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (-D * R ^ 2 + a * s ^ 2)]

/-- The residual exponential can be chosen with an arbitrary decay rate,
uniformly for all source events. -/
theorem source_square_event (d : ℕ) (σ : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ B > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (R : ℝ) (s : Set (Signal d)),
      (∫ x in s, ‖x‖ ^ 2 ∂sourceLaw d σ) ≤
        B * R ^ 2 * (sourceLaw d σ).real s + C * Real.exp (-D * R ^ 2) := by
  haveI := sourceLaw_isGaussian d σ
  obtain ⟨a,ha,hi⟩ := IsGaussian.exists_integrable_exp_sq (sourceLaw d σ)
  let f : Signal d → ℝ := fun x => Real.exp (a * ‖x‖ ^ 2)
  have hf : Integrable f (sourceLaw d σ) := hi
  have hp (x : Signal d) : 0 ≤ f x := (Real.exp_pos _).le
  have h0 : 0 ≤ ∫ x, f x ∂sourceLaw d σ := integral_nonneg hp
  refine ⟨2 * D / a,by positivity, (2 / a) * (∫ x, f x ∂sourceLaw d σ),
    by positivity, fun R s => ?_⟩
  let L := (2 / a) * Real.exp (-D * R ^ 2)
  have hl : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ ∫ x in s, ((2 * D / a) * R ^ 2 + L * f x) ∂sourceLaw d σ := by
      apply integral_mono (source_square_integrable d σ).restrict
        ((integrable_const _).add (hf.restrict.const_mul L))
      exact fun x => split_exp_bound ha hD R ‖x‖
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hf.restrict.const_mul L),
        setIntegral_const, smul_eq_mul, integral_const_mul]
      have hm : (∫ x in s, f x ∂sourceLaw d σ) ≤ (∫ x, f x ∂sourceLaw d σ) :=
        setIntegral_le_integral hf (ae_of_all _ hp)
      have he := mul_le_mul_of_nonneg_left hm hl
      dsimp only [L] at he ⊢
      linarith

#print axioms source_square_event
end Journal.Gaussian

