import Gaussian.ClassicalTarget
import Gaussian.PenaltyRescaling

namespace Journal.Gaussian.Threshold

open Set

noncomputable def penaltyExponent (σ : ℝ) : ℝ :=
  crossoverPower σ * effortCoefficient σ - (1 - crossoverPower σ)

theorem effortCoefficient_pos {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < effortCoefficient σ :=
  div_pos (by linarith) (rareSlope_pos hσ)

theorem crossoverPower_range {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < crossoverPower σ ∧ crossoverPower σ < 1 := by
  have ha := signalRadius_gt_two hσ
  have hap : 0 < signalRadius σ := by linarith
  unfold crossoverPower crossoverSlope
  exact ⟨div_pos (by linarith) hap, (div_lt_iff₀ hap).mpr (by linarith)⟩

theorem penaltyExponent_pos {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < penaltyExponent σ := by
  have ha := signalRadius_gt_two hσ
  have hθ := (crossoverPower_range hσ).2
  have hC := effort_radius_identity hσ
  have hθa := crossover_power_identity hσ
  have hprod : penaltyExponent σ * (signalRadius σ - 2) = 1 - crossoverPower σ := by
    unfold penaltyExponent
    nlinarith only [hθa, congrArg ((crossoverPower σ) * ·) hC]
  exact pos_of_mul_pos_left (hprod ▸ sub_pos.mpr hθ) (by linarith)

noncomputable def weightedScalarGain (σ ω m z : ℝ) : ℝ :=
  scalarModeGain (signalRadius σ) (rareSlope σ) (effortCoefficient σ) (crossoverPower σ)
    (ω * crossoverConstant σ) m z

noncomputable def weightedScalarMaximum (σ ω : ℝ) : ℝ :=
  penaltyGainFactor (penaltyExponent σ) ω * gaussianScalarMaximum σ

theorem gaussianScalarGain_le_maximum {σ m : ℝ} (hσ : 1 / 2 < σ) (hm : 0 < m) (z : ℝ) :
    gaussianScalarGain σ m z ≤ gaussianScalarMaximum σ := by
  have ha : 0 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
  have hθ := (crossoverPower_range hσ).1
  have hη := penaltyExponent_pos hσ
  have hsign : 0 < effortCoefficient σ + (crossoverPower σ - 1) / crossoverPower σ := by
    apply (lt_of_mul_lt_mul_right ?_ hθ.le)
    rw [zero_mul, add_mul, div_mul_cancel₀ _ hθ.ne']
    unfold penaltyExponent at hη
    linarith
  obtain ⟨m₀, hm₀, z₀, _, hmax⟩ := scalarModeGain_exists_positive_maximum ha (rareSlope_pos hσ)
    hθ (crossoverConstant_pos hσ) hsign
  apply le_csSup
  · exact ⟨gaussianScalarGain σ m₀ z₀, by rintro _ ⟨x, hx, y, rfl⟩; exact hmax x hx y⟩
  · exact ⟨m, hm, z, rfl⟩

theorem weightedScalarMaximum_spec {σ ω : ℝ} (hσ : 1 / 2 < σ) (hω : 0 < ω) :
    0 < weightedScalarMaximum σ ω ∧
    (∃ m > 0, ∃ z, weightedScalarGain σ ω m z = weightedScalarMaximum σ ω) ∧
    (∀ m > 0, ∀ z, weightedScalarGain σ ω m z ≤ weightedScalarMaximum σ ω) := by
  let l := penaltyGainFactor (penaltyExponent σ) ω
  have hl : 0 < l := Real.exp_pos _
  have hη := penaltyExponent_pos hσ
  have rescale (m z : ℝ) (hm : 0 < m) :
      weightedScalarGain σ ω (l * m) (z - effortCoefficient σ * Real.log l) =
        l * gaussianScalarGain σ m z :=
    scalarModeGain_rescale_penalty (rareSlope_pos hσ) hω hm hη.ne'
  refine ⟨mul_pos hl (gaussianScalarMaximum_spec hσ).1, ?_, ?_⟩
  · obtain ⟨m, hm, z, hv⟩ := (gaussianScalarMaximum_spec hσ).2
    refine ⟨l * m, mul_pos hl hm, z - effortCoefficient σ * Real.log l, ?_⟩
    rw [rescale _ _ hm, hv]
    rfl
  · intro m hm z
    have hu := rescale (m / l) (z + effortCoefficient σ * Real.log l) (div_pos hm hl)
    rw [mul_div_cancel₀ _ hl.ne', add_sub_cancel_right] at hu
    rw [hu]
    exact mul_le_mul_of_nonneg_left (gaussianScalarGain_le_maximum hσ (div_pos hm hl) _) hl.le

theorem weightedScalarMaximum_one (σ : ℝ) : weightedScalarMaximum σ 1 = gaussianScalarMaximum σ := by
  simp [weightedScalarMaximum, penaltyGainFactor]

end Journal.Gaussian.Threshold
