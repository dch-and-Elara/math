import Comparison.Cross

namespace Journal.OuterSource

open Gaussian Comparison Posterior MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

variable {d : ℕ}

/-- Integrating out the original sender mark leaves the posterior of the source,
conditional on the observation in the actual affine comparison law. -/
theorem affine_lintegral_posterior (σ a : ℝ) (p : NonSignalingPolicy d)
    {f : Signal d × ReceiverMark d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f (receiverTranscript s) ∂law σ p (affineAction a)) =
      ∫⁻ r : ReceiverMark d, ENNReal.ofReal (observationPDF (a * σ) r.1) *
        (∫⁻ z, f (updateSource σ a r.1 z, r) ∂sourceLaw d 1) ∂receiverBase p := by
  let w : Signal d × ReceiverMark d → ℝ≥0∞ := fun z => noiseLikelihood (z.2.1 - a • z.1)
  have hw : Measurable w := (noiseLikelihood_measurable d).comp (by fun_prop)
  rw [← lintegral_map hf measurable_receiverTranscript, law_affine_map_receiverTranscript]
  change (∫⁻ z, f z ∂((sourceLaw d σ).prod (receiverBase p)).withDensity w) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf, lintegral_prod_symm' _ (hw.mul hf)]
  refine lintegral_congr fun r => ?_
  exact posterior_lintegral σ a r.1 (fun x => f (x, r))
    (hf.comp (measurable_id.prodMk measurable_const))

private theorem variance_ge_one (a : ℝ) : 1 ≤ variance a :=
  le_add_of_nonneg_right (sq_nonneg _)

private theorem scale_ge_one (a : ℝ) : 1 ≤ scale a := by
  simpa only [scale, Real.sqrt_one] using Real.sqrt_le_sqrt (variance_ge_one a)

/-- The conditional Gaussian has noise scale at most σ and its displacement
from zero is bounded by the source-observation regression coefficient. -/
theorem norm_updateSource_le {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) (y z : Signal d) :
    ‖updateSource σ a y z‖ ≤ σ * ‖z‖ + σ^2 * |a| * ‖y‖ := by
  let q := a * σ
  have hinv : (scale q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_ge_one q)
  have hcenter : ‖Posterior.center q y‖ ≤ |q| * ‖y‖ := by
    unfold Posterior.center
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (variance_pos q)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (abs_nonneg _) (variance_ge_one q)) (norm_nonneg _)
  unfold updateSource
  change ‖σ • ((scale q)⁻¹ • z + Posterior.center q y)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
  calc
    _ ≤ σ * (‖(scale q)⁻¹ • z‖ + ‖Posterior.center q y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hσ
    _ ≤ σ * (‖z‖ + |q| * ‖y‖) := by
      apply mul_le_mul_of_nonneg_left _ hσ
      apply add_le_add _ hcenter
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos q))]
      exact mul_le_of_le_one_left (norm_nonneg _) hinv
    _ = _ := by unfold q; rw [abs_mul, abs_of_nonneg hσ]; ring

theorem posterior_event_subset {σ η M R a : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (ha : σ^2 * |a| * M ≤ η/2) {y z : Signal d} (hy : ‖y‖ ≤ M*R)
    (hz : η*R ≤ ‖updateSource σ a y z‖) :
    (η/(2*σ))*R ≤ ‖z‖ := by
  have h₀ := norm_updateSource_le hσ.le a y z
  have h₁ := mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg σ) (abs_nonneg a))
  have h₂ := mul_le_mul_of_nonneg_right ha hR
  have h₃ : η * R / 2 ≤ σ * ‖z‖ := by linarith only [hz, h₀, h₁, h₂]
  have h₄ : (η / (2 * σ)) * R * σ = η * R / 2 := by field_simp
  apply le_of_mul_le_mul_right _ hσ
  rw [h₄, mul_comm ‖z‖ σ]
  exact h₃

private theorem measurableSet_norm_tail (b : ℝ) : MeasurableSet {z : Signal d | b ≤ ‖z‖} :=
  measurableSet_le measurable_const measurable_id.norm

/-- A dimension-dependent Gaussian exponential moment bounds the standard
source tail uniformly in its radius. -/
theorem standard_tail_exp_bound (d : ℕ) :
    ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ b ≥ (0 : ℝ),
      sourceLaw d 1 {z | b ≤ ‖z‖} ≤ ENNReal.ofReal (C * Real.exp (-(ρ*b^2))) := by
  let := sourceLaw_isGaussian d 1
  obtain ⟨ρ, hρ, hi⟩ := IsGaussian.exists_integrable_exp_sq (sourceLaw d 1)
  let f : Signal d → ℝ := fun z => Real.exp (ρ * ‖z‖^2)
  let K := ∫ z, f z ∂sourceLaw d 1
  have hK : 0 ≤ K := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨ρ, hρ, K+1, by linarith, fun b hb => ?_⟩
  let A : Set (Signal d) := {z | b ≤ ‖z‖}
  let w := Real.exp (-(ρ*b^2))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  calc
    _ = ∫⁻ z, A.indicator (fun _ => 1) z ∂sourceLaw d 1 :=
      (lintegral_indicator_one (measurableSet_norm_tail b)).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (w * f z) ∂sourceLaw d 1 := by
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hs := pow_le_pow_left₀ hb (show b ≤ ‖z‖ from hz) 2
        unfold w f
        rw [← Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hs hρ.le])
      · simp [Set.indicator_of_notMem hz]
    _ = ENNReal.ofReal (w * K) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul w)
        (ae_of_all _ fun z => mul_nonneg hw (Real.exp_pos _).le), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_comm (K+1) w]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hw)

end

end Journal.OuterSource
