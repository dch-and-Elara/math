
import Gaussian.GainComparison
import Gaussian.SphericalCode
import Mathlib.Probability.Distributions.Gaussian.Real

namespace Journal.Gaussian

open Filter
open scoped Topology

noncomputable def rareSlope (σ : ℝ) : ℝ := 4 * σ / (4 * σ ^ 2 - 1)
noncomputable def crossoverSlope (σ : ℝ) : ℝ := signalRadius σ - 1
noncomputable def effortCoefficient (σ : ℝ) : ℝ := 2 * σ / rareSlope σ
noncomputable def crossoverPower (σ : ℝ) : ℝ := crossoverSlope σ / signalRadius σ
noncomputable def sourceLogShift (σ : ℝ) : ℝ := (signalRadius σ + 1) / (2 * σ)

noncomputable def observationScale (t : ℝ) : ℝ := Real.sqrt (2 * Real.log (1 / t))

noncomputable def sourceThreshold (σ t : ℝ) : ℝ :=
  rareSlope σ * observationScale t +
    sourceLogShift σ * Real.log (observationScale t) / observationScale t

noncomputable def rareMassScale (σ t : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 (sourceThreshold σ t) / observationScale t

/-- The normalizing factor Ψ* t P in the three manuscript theorems. -/
noncomputable def firstGainScale (ψStar σ t : ℝ) : ℝ := ψStar * t * rareMassScale σ t

theorem rareSlope_pos {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < rareSlope σ := by
  unfold rareSlope
  exact div_pos (by linarith) (by nlinarith)

theorem crossover_identity {σ : ℝ} (hσ : 1 / 2 < σ) :
    crossoverSlope σ ^ 2 = 1 + rareSlope σ ^ 2 := by
  have hden : 0 < 4 * σ ^ 2 - 1 := by nlinarith
  unfold crossoverSlope signalRadius rareSlope
  generalize hD : 4 * σ ^ 2 - 1 = D at hden ⊢
  field_simp [hden.ne']
  rw [← hD]
  ring

theorem effort_radius_identity {σ : ℝ} (hσ : 1 / 2 < σ) :
    effortCoefficient σ * (signalRadius σ - 2) = 1 := by
  have hden : 0 < 4 * σ ^ 2 - 1 := by nlinarith
  have hσpos : 0 < σ := by linarith
  unfold effortCoefficient signalRadius rareSlope
  generalize hD : 4 * σ ^ 2 - 1 = D at hden ⊢
  field_simp [hden.ne', hσpos.ne']
  rw [← hD]
  ring

theorem crossover_power_identity {σ : ℝ} (hσ : 1 / 2 < σ) :
    crossoverPower σ * signalRadius σ = signalRadius σ - 1 := by
  have hr : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hσ)
  unfold crossoverPower crossoverSlope
  exact div_mul_cancel₀ _ hr.ne'

theorem firstGainScale_pos {ψStar σ t : ℝ} (hψ : 0 < ψStar) (ht : 0 < t) (ht1 : t < 1) :
    0 < firstGainScale ψStar σ t := by
  have hlog : 0 < Real.log (1 / t) :=
    Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht1))
  have hR : 0 < observationScale t := Real.sqrt_pos.2 (by linarith)
  have hφ := ProbabilityTheory.gaussianPDFReal_pos 0 1 (sourceThreshold σ t) (by norm_num)
  exact mul_pos (mul_pos hψ ht) (div_pos hφ hR)

theorem firstGainScale_eventually_pos {ψStar σ : ℝ} (hψ : 0 < ψStar) :
    ∀ᶠ t in cheapLimit, 0 < firstGainScale ψStar σ t :=
  eventually_cheapLimit_iff.mpr ⟨1, by norm_num, fun _ ht ht1 => firstGainScale_pos hψ ht ht1⟩

#print axioms crossover_identity
#print axioms effort_radius_identity
#print axioms firstGainScale_eventually_pos

end Journal.Gaussian
