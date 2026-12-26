import AxisCode.Cardinality
import Gaussian.ClassicalAssembly
import Gaussian.QuantumValueFinite
import Gaussian.Randomization
import LinearControl.Value

namespace Journal.AxisGain

open Filter Journal.Gaussian
open scoped ENNReal Topology

/-- The improvement over the affine optimum for the actual randomized cost. -/
noncomputable def randomizedGain (d : ℕ) (σ t : ℝ) : ℝ :=
  (affineValue d σ t).toReal - (randomizedValue d σ t).toReal

/-- Randomization leaves the classical first-order coefficient unchanged. -/
theorem randomized_firstGain (d : ℕ) (hd : 1 ≤ d) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun t => randomizedGain d σ t / firstGainScale (gaussianScalarMaximum σ) σ t)
      cheapLimit (𝓝 (sphericalCodeNumber d (signalRadius σ) : ℝ)) := by
  simp only [randomizedGain, randomizedValue_eq]
  change ClassicalFirstGainTarget d σ
  exact classicalFirstGain d hd σ hσ

private theorem randomized_firstGain_one {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun t => randomizedGain 1 σ t / firstGainScale (gaussianScalarMaximum σ) σ t)
      cheapLimit (𝓝 (2 : ℝ)) := by
  have hradius : 1 ≤ signalRadius σ := by linarith [signalRadius_gt_two hσ]
  simpa [AxisCode.sphericalCodeNumber_one hradius] using randomized_firstGain 1 le_rfl hσ

private theorem affineValue_toReal_mul_one (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    (affineValue d σ t).toReal = (d : ℝ) * (affineValue 1 σ t).toReal := by
  rw [LinearControl.affineValue_toReal_eq d σ t ht, LinearControl.affineValue_toReal_eq 1 σ t ht]
  simp only [Nat.cast_one, one_mul, mul_assoc]

private theorem randomizedValue_ne_top (d : ℕ) (σ t : ℝ) : randomizedValue d σ t ≠ ⊤ := by
  rw [randomizedValue_eq]
  exact (deterministicValue_lt_top d σ t).ne

/-- In dimension at least two the vector optimum strictly beats the sum of scalar optima. -/
theorem eventually_randomizedValue_lt_mul_one {d : ℕ} (hd : 2 ≤ d) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    ∀ᶠ t in cheapLimit, randomizedValue d σ t < (d : ℝ≥0∞) * randomizedValue 1 σ t := by
  have hcode : 2 * d + 2 ≤ sphericalCodeNumber d (signalRadius σ) :=
    AxisCode.two_mul_add_two_le_sphericalCodeNumber hd (signalRadius_gt_two hσ).le
  have hcodeReal : 2 * (d : ℝ) + 2 ≤ (sphericalCodeNumber d (signalRadius σ) : ℝ) := by
    exact_mod_cast hcode
  have hgap : (d : ℝ) * 2 < (sphericalCodeNumber d (signalRadius σ) : ℝ) := by
    linarith
  have hlimit := (randomized_firstGain d (by omega) hσ).sub
    ((randomized_firstGain_one hσ).const_mul (d : ℝ))
  have hgain := (tendsto_order.mp hlimit).1 0 (sub_pos.mpr hgap)
  have hscale := firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec hσ).1
  have htariff : ∀ᶠ t : ℝ in cheapLimit, 0 ≤ t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht.le⟩
  filter_upwards [hgain, hscale, htariff] with t hgt hs ht
  have hnormalized :
      (d : ℝ) * (randomizedGain 1 σ t / firstGainScale (gaussianScalarMaximum σ) σ t) <
        randomizedGain d σ t / firstGainScale (gaussianScalarMaximum σ) σ t :=
    sub_pos.mp hgt
  rw [← mul_div_assoc] at hnormalized
  have hraw := (div_lt_div_iff_of_pos_right hs).mp hnormalized
  unfold randomizedGain at hraw
  rw [affineValue_toReal_mul_one d σ t ht] at hraw
  have hfinite := ENNReal.mul_ne_top (by simp : (d : ℝ≥0∞) ≠ ⊤)
    (randomizedValue_ne_top 1 σ t)
  apply (ENNReal.toReal_lt_toReal (randomizedValue_ne_top d σ t) hfinite).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  linarith only [hraw]

/-- The strict inequality holds throughout a positive interval of tariffs. -/
theorem randomizedValue_lt_mul_one {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      randomizedValue d σ t < (d : ℝ≥0∞) * randomizedValue 1 σ t :=
  eventually_cheapLimit_iff.mp (eventually_randomizedValue_lt_mul_one hd hσ)

/-- The vector gain divided by the one-dimensional gain. -/
theorem randomizedGain_ratio_tendsto (d : ℕ) (hd : 1 ≤ d) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun t => randomizedGain d σ t / randomizedGain 1 σ t) cheapLimit
      (𝓝 ((sphericalCodeNumber d (signalRadius σ) : ℝ) / 2)) := by
  have hlimit := (randomized_firstGain d hd hσ).div (randomized_firstGain_one hσ)
    (by norm_num : (2 : ℝ) ≠ 0)
  apply hlimit.congr'
  filter_upwards [firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec hσ).1]
    with t hs
  exact div_div_div_cancel_right₀ hs.ne' _ _

end Journal.AxisGain