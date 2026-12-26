import Gaussian.CodeGain
import NSGain.Lower
import Lenses.StrictCoefficient

namespace Journal.Gaussian
open Journal.CapPacking Filter
open scoped Topology ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- The nonsignalling achievable coefficient, for the physical infimum and
the normalized spherical area of the reference cap. -/
theorem nonsignalingGainLower (d : ℕ) (hd : 2 ≤ d) {σ : ℝ} (hs : 1/2 < σ) :
    GainLower cheapLimit (relativeGain d σ (nonsignalingValue d σ))
      (1 / f_d d hd (signalRadius σ)) :=
  NSGain.nonsignaling_gain_lower d hd hs

noncomputable def capRatio {d : ℕ} {θ : ℝ} (p : Lenses.General.StrictCapData d θ) :=
  (p.F - p.Δ) / (p.F^2 - p.Δ)

theorem capRatio_pos {d : ℕ} {θ : ℝ} (p : Lenses.General.StrictCapData d θ) :
    0 < capRatio p := by
  apply div_pos _ p.centered_pos
  nlinarith [p.area_mem.1,p.area_mem.2,p.centered_pos]

/-- In every physical dimension at least three, the nonsignalling gain
strictly exceeds the chosen spherical-kernel coefficient at small tariffs. -/
theorem nonsignaling_above_ratio (d : ℕ) {σ : ℝ} (hs : 1/2 < σ)
    (p : Lenses.General.StrictCapData d (Real.arcsin (1 / signalRadius σ))) :
    capRatio p < 1 / f_d (d+3) (by omega) (signalRadius σ) ∧
    ∀ᶠ t in cheapLimit, capRatio p <
      relativeGain (d+3) σ (nonsignalingValue (d+3) σ) t := by
  have h : capRatio p < 1 / f_d (d+3) (by omega) (signalRadius σ) := by
    rw [f_d_eq_lenses,one_div (Lenses.General.capArea d _)]
    exact p.strict_coefficient
  exact ⟨h,nonsignalingGainLower _ (by omega) hs _ h⟩

/-- Both constructive sides and the exact four-dimensional code are
discharged. The remaining hypotheses are the two strategy converses. -/
theorem fixedFive_of_two_upper_bounds
    (hclass : ∀ σ : ℝ, 1/2 < σ →
      GainUpper cheapLimit (relativeGain 4 σ (deterministicValue 4 σ))
        (sphericalCodeNumber 4 (signalRadius σ) : ℝ))
    (hquant : ∀ σ : ℝ, 1/2 < σ →
      ∃ p : Lenses.General.StrictCapData 1 (Real.arcsin (1 / signalRadius σ)),
      GainUpper cheapLimit (relativeGain 4 σ (quantumValue 4 σ)) (capRatio p)) :
    GaussianTrichotomyFixedFiveTarget := by
  obtain ⟨s,hs,hcode⟩ := physical_sphericalCodeNumber_four
  apply fixedFive_of_converses (s := s)
  · intro σ hσ
    have hh := hclass σ (hs.trans hσ)
    rw [hcode σ hσ,Nat.cast_ofNat] at hh
    exact hh
  · intro σ hσ
    have h := hs.trans hσ
    obtain ⟨p,hp⟩ := hquant σ h
    exact ⟨capRatio p,1 / f_d 4 (by decide) (signalRadius σ),hp,
      nonsignalingGainLower 4 (by decide) h,(nonsignaling_above_ratio 1 h p).1⟩

#print axioms nonsignalingGainLower
#print axioms nonsignaling_above_ratio
#print axioms fixedFive_of_two_upper_bounds
end Journal.Gaussian
