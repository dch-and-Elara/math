import GainExponent.Scalar
import Gaussian.Exponent

namespace Journal.GainExponent

open Gaussian Coarse Filter MeasureTheory
open scoped Topology

variable {d : ℕ}

/-- Transfer a uniform scalar budget to the physical discarded probability
of every near-gain policy at the same values of the tariff. -/
theorem near_mass_upper_of_budget {σ γ η ξ C : ℝ}
    (hgap : rareSlope σ ^ 2 - η < ξ)
    (hbudget : ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p * observationScale t ^ 2 ≤ C * t ^ ξ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p ≤ rareMassScale σ t * t ^ (-η) := by
  filter_upwards [hbudget, eventually_le_rareMassScale_rpow_neg_of_le_mul_sq (C := C) σ hgap]
    with t hb h
  exact fun p hp => h (discardedProbability σ t p) measureReal_nonneg (hb p hp)

/-- The upstream correction estimate supplies the subcritical budget at the
radius and power selected by the scalar bridge. -/
theorem near_mass_upper {σ γ : ℝ} (hσ : 1 / 2 < σ) (hγ : 0 < γ)
    (hc : CorrectionSmall d σ γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p ≤ rareMassScale σ t * t ^ (-η) := by
  obtain ⟨ε, hε, ξ, hξ, hL, hrate, hgap⟩ := exists_subcritical_exponent hσ hη
  exact near_mass_upper_of_budget hgap (near_exponent_bound hσ hγ hε hL hξ hrate hc)

/-- Absorb every fixed positive power of the tariff and natural power of
the observation scale, uniformly in the near-gain policy. -/
theorem near_mass_mul_rpow_pow_le_of_upper {σ γ : ℝ}
    (hupper : ∀ η > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p ≤ rareMassScale σ t * t ^ (-η))
    {v : ℝ} (hv : 0 < v) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p * t ^ v * observationScale t ^ N ≤ δ * rareMassScale σ t := by
  have hhalf : v / 2 < v := by linarith
  filter_upwards [hupper (v / 2) (half_pos hv),
    eventually_mul_rpow_pow_le_of_le σ hhalf N hδ] with t hq h
  exact fun p hp => h (discardedProbability σ t p) (hq p hp)

theorem near_mass_mul_rpow_pow_le {σ γ : ℝ} (hσ : 1 / 2 < σ) (hγ : 0 < γ)
    (hc : CorrectionSmall d σ γ) {v : ℝ} (hv : 0 < v) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      discardedProbability σ t p * t ^ v * observationScale t ^ N ≤ δ * rareMassScale σ t :=
  near_mass_mul_rpow_pow_le_of_upper (fun _ hη => near_mass_upper hσ hγ hc hη) hv N hδ

end Journal.GainExponent
