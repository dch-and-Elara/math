import Gaussian.NearGain
import RateBridge.Asymptotics
import Localization.Bounds

namespace Journal.Gaussian
open Coarse Comparison ComparisonBound Posterior Filter MeasureTheory RateBridge
open scoped Topology ENNReal

variable {d : ℕ}
set_option maxHeartbeats 500000

theorem discardedProbability_sender (σ t : ℝ) (p : NonSignalingPolicy d) :
    discardedProbability σ t p = (senderLaw σ p).real
      (Localization.discarded (affineSlope σ t) (1/4 * observationScale t)) := by
  rw [show 1/4 * observationScale t = observationScale t / 4 by ring]
  unfold discardedProbability Measure.real
  rw [discarded_eq_preimage,← Measure.map_apply measurable_senderMark (measurableSet_discardedMark _ _),
    ← law_actual, law_map_senderMark σ p measurable_snd]
  rfl

theorem discardedTracking_eq (σ a h : ℝ) (p : NonSignalingPolicy d)
    (hm : FiniteActionMoments σ p) :
    Localization.discardedTracking σ a h p = ENNReal.ofReal (discardedTrackingSquare σ a h p) := by
  have htV : Integrable (fun s => ‖s.2.1 - s.2.2‖ ^ 2) (actualLaw σ p) :=
    ((actual_memLp_outputs σ p hm).1.sub (actual_memLp_outputs σ p hm).2).integrable_norm_pow (by decide)
  exact (ofReal_integral_eq_lintegral_ofReal htV.restrict (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem near_mass_lower (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      t ^ η * rareMassScale σ t ≤ discardedProbability σ t p := by
  obtain ⟨K,hK,h⟩ := near_bounds d σ γ hγ
  filter_upwards [h,eventually_rpow_mul_rareMassScale_le_of_le_mul_sq σ hη hK.le] with t ht he
  exact fun p hp => he _ (ht p hp).rare

theorem near_power_lower (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      t ^ (rareSlope σ ^ 2 + η) ≤ discardedProbability σ t p := by
  have h : 0 < η/2 := by positivity
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  filter_upwards [ht,near_mass_lower d σ γ hγ h,rareMassScale_eventually_rpow_bounds σ h]
    with t ht hm hr
  intro p hp
  rw [show rareSlope σ ^ 2 + η = η/2 + (rareSlope σ ^ 2 + η/2) by ring,Real.rpow_add ht]
  exact (mul_le_mul_of_nonneg_left hr.1 (Real.rpow_pos_of_pos ht _).le).trans (hm p hp)

theorem affineSlope_zero_limit (σ : ℝ) :
    Tendsto (affineSlope σ) cheapLimit (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (affineSlope_limit σ).mul ht
  rw [one_mul] at h
  exact h.congr' (eventually_cheapLimit_iff.mpr
    ⟨1,zero_lt_one,fun _ h _ => div_mul_cancel₀ _ h.ne'⟩)

theorem affineGain_zero_limit (σ : ℝ) :
    Tendsto (fun t => gain (affineSlope σ t * σ)) cheapLimit (𝓝 0) := by
  have h := ((affineSlope_zero_limit σ).mul_const σ).pow 2
  have h' := h.div (h.const_add 1) (by norm_num)
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div] at h'
  exact h'

#print axioms near_power_lower
#print axioms discardedProbability_sender
#print axioms discardedTracking_eq
#print axioms affineGain_zero_limit
end Journal.Gaussian
