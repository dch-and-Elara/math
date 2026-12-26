import Readout.OfferedTracking
import Posterior.Affine

namespace Journal.Receiver
open Journal.Gaussian Journal.Readout Filter MeasureTheory
open scoped ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

noncomputable def channelLoss (σ : ℝ) (p : NonSignalingPolicy 4) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ∂actualLaw σ p

theorem cost_components (σ t : ℝ) (p : NonSignalingPolicy 4) :
    policyCost σ t p =
    ENNReal.ofReal t * (∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) ∂actualLaw σ p)
      + channelLoss σ p := by
  unfold policyCost channelLoss
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem real_cost_components {σ t : ℝ} (ht : 0 ≤ t) {p : NonSignalingPolicy 4}
    (hm : FiniteActionMoments σ p) :
    (policyCost σ t p).toReal = t * channelEffort σ p + (channelLoss σ p).toReal := by
  have h : policyCost σ t p < ⊤ := policyCost_finite_of_moments hm
  rw [cost_components,ENNReal.add_lt_top] at h
  rw [cost_components,ENNReal.toReal_add h.1.ne h.2.ne,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht]
  rfl

theorem actual_posterior_identity (σ t : ℝ) : AffineTrackingIdentity σ t := by
  intro y v
  rw [ENNReal.ofReal_mul (outputDensity_nonneg σ t y), norm_sub_rev v]
  exact Posterior.affine_posterior_lintegral_square σ t y v

noncomputable def isotropicPolicy (σ t : ℝ) : DeterministicPolicy 4 where
  sender x := affineSlope σ t • x
  receiver y := betaSlope σ t • y
  sender_measurable := by fun_prop
  receiver_measurable := by fun_prop

theorem isotropic_effort (σ t : ℝ) :
    channelEffort σ (isotropicPolicy σ t).toNonSignaling = affineSenderEffort σ t := by
  unfold channelEffort
  rw [DeterministicPolicy.actualLaw_lintegral _ _ (by fun_prop)]
  have h (x : Signal 4) :
      (∫⁻ y, noiseLikelihood (y - affineSlope σ t • x) *
        ENNReal.ofReal (‖affineSlope σ t • x - x‖ ^ 2)) =
        ENNReal.ofReal (‖affineSlope σ t • x - x‖ ^ 2) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_sub_right_eq_self,
      noiseLikelihood_integrates_to_one,one_mul]
  change (∫⁻ x, ∫⁻ y, noiseLikelihood (y - affineSlope σ t • x) *
    ENNReal.ofReal (‖affineSlope σ t • x - x‖ ^ 2) ∂volume ∂sourceLaw 4 σ).toReal = _
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (baselineEffort_integrable σ _) (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  rfl

theorem isotropic_tracking (σ t : ℝ) :
    channelLoss σ (isotropicPolicy σ t).toNonSignaling = affineBaselineTracking σ t := by
  unfold channelLoss affineBaselineTracking affineSourceTracking trackingTerm
  rw [DeterministicPolicy.actualLaw_lintegral _ _ (by fun_prop)]
  have hn : Measurable (fun xy : Signal 4 × Signal 4 =>
      noiseLikelihood (xy.2 - affineSlope σ t • xy.1)) :=
    (noiseLikelihood_measurable 4).comp (by fun_prop)
  have h : Measurable (fun xy : Signal 4 × Signal 4 =>
      noiseLikelihood (xy.2 - affineSlope σ t • xy.1) *
        ENNReal.ofReal (‖affineSlope σ t • xy.1 - betaSlope σ t • xy.2‖ ^ 2)) :=
    hn.mul (by fun_prop)
  exact lintegral_lintegral_swap (μ := sourceLaw 4 σ) (ν := volume)
    (f := fun x y => noiseLikelihood (y - affineSlope σ t • x) *
      ENNReal.ofReal (‖affineSlope σ t • x - betaSlope σ t • y‖ ^ 2)) h.aemeasurable

#print axioms actual_posterior_identity
#print axioms isotropic_tracking
#print axioms isotropic_effort
end Journal.Receiver

