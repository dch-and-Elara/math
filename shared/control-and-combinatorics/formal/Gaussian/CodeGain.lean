import Gaussian.PhysicalGain
import ClassicalAchieve.Lower
import ThreePoint.Kissing
import Planar.Code

namespace Journal.Gaussian
open Filter
open scoped Topology ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable def relativeGain (d : ℕ) (σ : ℝ) (value : ℝ → ℝ≥0∞) :=
  normalizedGain (fun t => (affineValue d σ t).toReal) (fun t => (value t).toReal)
    (firstGainScale (gaussianScalarMaximum σ) σ)

theorem classicalGainLower (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    GainLower cheapLimit (relativeGain d σ (deterministicValue d σ))
      (sphericalCodeNumber d (signalRadius σ) : ℝ) :=
  ClassicalAchieve.deterministic_gain_lower d hs

theorem quantumGainLower_of_code (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    GainLower cheapLimit (relativeGain d σ (quantumValue d σ))
      (sphericalCodeNumber d (signalRadius σ) : ℝ) := by
  intro k hk
  have hscale := firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec hs).1
  filter_upwards [classicalGainLower d hs k hk, hscale] with t ht h
  exact ht.trans_le (div_le_div_of_nonneg_right
    (sub_le_sub_left (real_values_nonnegative_ordered d σ t).2.2 _) h.le)

theorem planarCodeNumber {a : ℝ} (ha : 1 < a) :
    sphericalCodeNumber 2 a = ⌊Real.pi / Real.arcsin (1 / a)⌋₊ :=
  Planar.planar_sphericalCodeNumber ha

theorem classicalFirstGain_iff_upper (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ClassicalFirstGainTarget d σ ↔ GainUpper cheapLimit
      (relativeGain d σ (deterministicValue d σ)) (sphericalCodeNumber d (signalRadius σ) : ℝ) :=
  ⟨fun h => gainUpper_of_tendsto h,fun h => tendsto_order.mpr ⟨classicalGainLower d hs,h⟩⟩

theorem planarQuantumFirstGain_iff_upper {σ : ℝ} (hs : 1/2 < σ) :
    Tendsto (relativeGain 2 σ (quantumValue 2 σ)) cheapLimit
      (𝓝 (sphericalCodeNumber 2 (signalRadius σ) : ℝ)) ↔
    GainUpper cheapLimit (relativeGain 2 σ (quantumValue 2 σ))
      (sphericalCodeNumber 2 (signalRadius σ) : ℝ) :=
  ⟨fun h => gainUpper_of_tendsto h, fun h => tendsto_order.mpr ⟨quantumGainLower_of_code 2 hs,h⟩⟩

/-- The exhibited strategy beats the exact spherical-code coefficient. The
uniform converse for unrestricted classical strategies is separate. -/
theorem fixedFive_beats_code :
    ∃ b > (1 : ℝ) / 2, ∀ σ > b, sphericalCodeNumber 4 (signalRadius σ) = 24 ∧
      ∀ᶠ t in cheapLimit,
      (sphericalCodeNumber 4 (signalRadius σ) : ℝ) < actualGain σ (normalDensityValue 4 σ) t := by
  obtain ⟨s,hs,h⟩ := physical_quantumGain_lower
  obtain ⟨r,hr,hr'⟩ := physical_sphericalCodeNumber_four
  refine ⟨max s r,hs.trans_le (le_max_left _ _), fun σ hσ => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hσ
  have hc := hr' σ h₂
  refine ⟨hc,(h σ h₁).1 _ ?_⟩
  rw [hc, Nat.cast_ofNat]
  exact (h σ h₁).2

#print axioms classicalGainLower
#print axioms quantumGainLower_of_code
#print axioms planarCodeNumber
#print axioms fixedFive_beats_code
end Journal.Gaussian
