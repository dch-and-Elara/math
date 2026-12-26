import PlanarNS.Packing
import NSGain.Lower
import Gaussian.Main

namespace Journal.PlanarNS

open Journal.Gaussian Journal.NSGain Filter
open scoped BigOperators ENNReal

/-- A finite regular fractional packing gives a strict gap above the planar
code coefficient at every nonintegral angular quotient. -/
theorem planar_nonsignaling_gain_above_code {σ : ℝ} (hσ : 1 / 2 < σ)
    (hnon : Real.pi / Real.arcsin (1 / signalRadius σ) ≠
      (⌊Real.pi / Real.arcsin (1 / signalRadius σ)⌋₊ : ℝ)) :
    ∃ g : ℝ, (sphericalCodeNumber 2 (signalRadius σ) : ℝ) < g ∧
      GainLower cheapLimit (relativeGain 2 σ (nonsignalingValue 2 σ)) g := by
  let a := signalRadius σ
  have ha : 1 < a := (by norm_num : (1 : ℝ) < 2).trans (signalRadius_gt_two hσ)
  obtain ⟨p, hp, hpack, hweight⟩ := exists_regular_packing_above_floor ha hnon
  let n := ⌊Real.pi / Real.arcsin (1 / a)⌋₊ * p + 1
  let e : Fin n → Signal 2 := regularDirection
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  let w : Fractional.Weights n :=
    ⟨fun _ => 1 / (p : ℝ), fun _ => (div_pos zero_lt_one hpR).le, fun _ =>
      (div_le_one hpR).mpr (by exact_mod_cast (show 1 ≤ p from hp))⟩
  have he : ∀ i, ‖e i‖ = 1 := regularDirection_norm
  have hi : Function.Injective e := regularDirection_injective n
  obtain ⟨_, m, hm, z, hopt⟩ := gaussianScalarMaximum_spec hσ
  let r := a / 2
  have hr : 1 < r := by dsimp only [r, a]; linarith [signalRadius_gt_two hσ]
  refine ⟨∑ i, w.mass i, ?_, ?_⟩
  · rw [Planar.planar_sphericalCodeNumber ha]
    exact hweight
  · exact fixed_packing_gain_lower w e he hi hσ hm z r hopt
      (witness_tracking_le w e he σ m z r)
      (missPenalty_limit w e he hi hσ hm hr hpack z)

/-- The strict nonsignaling versus quantum cost comparison in Theorem 4. -/
theorem eventually_nonsignalingValue_lt_quantumValue {σ : ℝ} (hσ : 1 / 2 < σ)
    (hnon : Real.pi / Real.arcsin (1 / signalRadius σ) ≠
      (⌊Real.pi / Real.arcsin (1 / signalRadius σ)⌋₊ : ℝ)) :
    ∀ᶠ t in cheapLimit, nonsignalingValue 2 σ t < quantumValue 2 σ t := by
  obtain ⟨g, hgap, hNS⟩ := planar_nonsignaling_gain_above_code hσ hnon
  have hQ := gainUpper_of_tendsto (planarQuantumFirstGain σ hσ)
  unfold relativeGain at hNS hQ
  have hscale := firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec hσ).1
  have hcost := eventually_cost_lt_of_gain_gap hscale hNS hQ hgap
  filter_upwards [hcost] with t ht
  exact (ENNReal.toReal_lt_toReal (nonsignalingValue_lt_top 2 σ t).ne
    (quantumValue_lt_top 2 σ t).ne).mp ht

end Journal.PlanarNS