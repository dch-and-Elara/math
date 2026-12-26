import Gaussian.PenaltyLimit
import Gaussian.ActualCost
import LinearControl.Value

namespace Journal.Receiver
open Journal.Gaussian Journal.Readout Journal.LinearControl Filter MeasureTheory
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem isotropic_slope (σ t : ℝ) :
    (slopeAffinePolicy 4 σ (affineSlope σ t)).toDeterministic = isotropicPolicy σ t := by
  have ext {p q : DeterministicPolicy 4} (hs : p.sender = q.sender)
      (hr : p.receiver = q.receiver) : p = q := by
    cases p
    cases q
    congr
  apply ext
  · funext x
    simp [AffinePolicy.toDeterministic,slopeAffinePolicy,isotropicPolicy]
  · funext x
    simp [AffinePolicy.toDeterministic,slopeAffinePolicy,isotropicPolicy,decoderSlope,betaSlope,
      mul_comm (σ ^ 2)]

theorem isotropic_finite (σ t : ℝ) :
    FiniteActionMoments σ (isotropicPolicy σ t).toNonSignaling := by
  rw [← isotropic_slope]
  exact affinePolicy_finiteActionMoments σ _

theorem baseline_finite (σ t : ℝ) : affineBaselineTracking σ t ≠ ⊤ := by
  have h := policyCost_finite_of_moments (t := t) (isotropic_finite σ t)
  rw [cost_components, ENNReal.add_lt_top,isotropic_tracking] at h
  exact h.2.ne

theorem real_affineValue (σ t : ℝ) (ht : 0 ≤ t) :
    (affineValue 4 σ t).toReal =
      t * affineSenderEffort σ t + (affineBaselineTracking σ t).toReal := by
  rw [affineValue_eq_of_nonneg 4 σ t ht,← slopeAffinePolicy_cost 4 σ t _ ht,isotropic_slope,
    real_cost_components ht (isotropic_finite σ t),isotropic_effort,isotropic_tracking]

noncomputable def realised (σ m z r t : ℝ) := witness σ m z t (nearestRule σ z r t)

theorem realised_loss (σ m z r t : ℝ) :
    (channelLoss σ (realised σ m z r t).toNonSignaling).toReal ≤
      (affineBaselineTracking σ t).toReal + ∑ i : Label, singlePenalty σ m z r t i +
        (missPenalty σ m z r t).toReal := by
  have h₁ := witness_tracking_le_offered_overlap σ m z r t (actual_posterior_identity σ t)
  have h₂ : (∑ i : Label, offeredOverlap σ m z r t i) ≤
      ENNReal.ofReal (∑ i : Label, singlePenalty σ m z r t i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => singlePenalty_nonneg σ m z r t i)]
    exact Finset.sum_le_sum fun i _ => offered_integral_bound σ m z r t i
  have hu := h₁.trans (add_le_add (add_le_add le_rfl h₂) le_rfl)
  have hb := baseline_finite σ t
  have hs := ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top (r := ∑ i : Label, singlePenalty σ m z r t i)⟩
  have hm := missPenalty_finite σ m z r t
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,hm⟩) hu
  rw [ENNReal.toReal_add hs hm, ENNReal.toReal_add hb ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => singlePenalty_nonneg σ m z r t i)] at h
  exact h

#print axioms real_affineValue
#print axioms realised_loss
end Journal.Receiver
