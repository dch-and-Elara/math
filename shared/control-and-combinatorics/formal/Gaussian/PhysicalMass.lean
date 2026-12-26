import Gaussian.CorrectionSplit
import CentralReceiver.Uniform
import ResidualBound.Bounds
import GainExponent.NearGain
import OuterReceiver.Affine

namespace Journal.Gaussian
open Coarse Comparison ComparisonBound Posterior MeasureTheory Filter
  CentralReceiver ResidualBound OuterReceiver
open scoped Topology
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ}

theorem correction_small (d : ℕ) {σ γ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ) :
    CorrectionSmall d σ γ := by
  intro δ hδ
  obtain ⟨A,hA,hz⟩ := zeroResidual_square_near d σ γ hγ
  obtain ⟨B,hB,hv⟩ := near_reference_receiverOffset_sq_discarded d σ γ hγ
  let η := δ / (4*A+B+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ν,hν,hj⟩ := near_affine_receiverOffset_sq_outer_source d (show 0 < σ by linarith) hγ hη
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hν' := ht.rpow_const (p := ν) (Or.inr hν.le)
  rw [Real.zero_rpow hν.ne'] at hν'
  have hp : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp _ => hp⟩
  filter_upwards [hp,(tendsto_order.mp ht).2 η hη,(tendsto_order.mp hν').2 (η^2) (by positivity),
    hz,hv,hj] with t ht he hsm hz hv hj
  intro p hp
  have h := hj p hp
  dsimp only at h
  have hq : 0 ≤ discardedProbability σ t p := measureReal_nonneg
  have hj' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm.le hq)
    (sq_nonneg _))
  obtain ⟨hz',hi⟩ := hz p hp
  have hh := reduce_correction_moments ht he.le hA hq (rareCorrection_split ht hη hp)
    hz' (hv p hp) (hi η) hj'
  rwa [show (4*A+B+1)*η = δ from mul_div_cancel₀ _ (by positivity)] at hh

/-- Uniform two-sided rate on all bounded policies attaining a fixed positive gain.
No tail, compactness, or small-correction hypothesis remains. -/
theorem near_mass_sandwich (d : ℕ) {σ γ η : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ) (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      t ^ η * rareMassScale σ t ≤ discardedProbability σ t p ∧
      discardedProbability σ t p ≤ rareMassScale σ t * t ^ (-η) := by
  filter_upwards [near_mass_lower d σ γ hγ hη,
    GainExponent.near_mass_upper hs hγ (correction_small d hs hγ) hη] with t hl hu
  exact fun p hp => ⟨hl p hp,hu p hp⟩

theorem near_power_error (d : ℕ) {σ γ v δ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    (hv : 0 < v) (N : ℕ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p * t ^ v * observationScale t ^ N ≤ δ * rareMassScale σ t :=
  GainExponent.near_mass_mul_rpow_pow_le hs hγ (correction_small d hs hγ) hv N hδ

#print axioms correction_small
#print axioms near_mass_sandwich
#print axioms near_power_error
end Journal.Gaussian
