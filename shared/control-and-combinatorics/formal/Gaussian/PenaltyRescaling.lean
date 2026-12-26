
import Gaussian.QuantumLimit
import Gaussian.SteeringGain

namespace Journal.Gaussian

/-- Scalar optimal-gain multiplier when the retained penalty has weight ω. -/
noncomputable def penaltyGainFactor (η ω : ℝ) : ℝ :=
  Real.exp (-Real.log ω / η)

theorem scalarModeGain_rescale_penalty {a b C θ K ω m z : ℝ}
    (hb : 0 < b) (hω : 0 < ω) (hm : 0 < m)
    (hη : θ * C - (1 - θ) ≠ 0) :
    let scale := penaltyGainFactor (θ * C - (1 - θ)) ω
    scalarModeGain a b C θ (ω * K) (scale * m) (z - C * Real.log scale) =
      scale * scalarModeGain a b C θ K m z := by
  let η := θ * C - (1 - θ)
  let scale := penaltyGainFactor η ω
  change scalarModeGain a b C θ (ω * K) (scale * m) (z - C * Real.log scale) =
    scale * scalarModeGain a b C θ K m z
  have hscale : 0 < scale := Real.exp_pos _
  have hlogScale : Real.log scale = -Real.log ω / η := Real.log_exp _
  have hlogmass : Real.log (b * (scale * m)) = Real.log (b * m) + Real.log scale := by
    rw [show b * (scale * m) = (b * m) * scale by ring,
      Real.log_mul (mul_pos hb hm).ne' hscale.ne']
  have he : Real.log ω + η * Real.log scale = 0 := by
    have hη' : η ≠ 0 := hη
    rw [hlogScale, ← mul_div_assoc, mul_div_cancel_left₀ _ hη']
    ring
  have hexp :
      Real.log ω + (θ * Real.log (scale * m) - θ * (z - C * Real.log scale)) =
        Real.log scale + (θ * Real.log m - θ * z) := by
    rw [Real.log_mul hscale.ne' hm.ne']
    have hdiff :
        Real.log ω + (θ * (Real.log scale + Real.log m) - θ * (z - C * Real.log scale)) -
            (Real.log scale + (θ * Real.log m - θ * z)) =
          Real.log ω + η * Real.log scale := by dsimp [η]; ring
    exact sub_eq_zero.mp (hdiff.trans he)
  have hpen :
      ω * Real.exp (θ * Real.log (scale * m) - θ * (z - C * Real.log scale)) =
        scale * Real.exp (θ * Real.log m - θ * z) := by
    calc
      _ = Real.exp (Real.log ω + (θ * Real.log (scale * m) - θ * (z - C * Real.log scale))) := by
        rw [Real.exp_add, Real.exp_log hω]
      _ = Real.exp (Real.log scale + (θ * Real.log m - θ * z)) := congrArg Real.exp hexp
      _ = _ := by rw [Real.exp_add, Real.exp_log hscale]
  unfold scalarModeGain
  rw [hlogmass, show ω * K * Real.exp (θ * Real.log (scale * m) -
      θ * (z - C * Real.log scale)) =
        K * (ω * Real.exp (θ * Real.log (scale * m) -
          θ * (z - C * Real.log scale))) by ring, hpen]
  ring

theorem quantumAveragingFactor_eq (η Δ : ℝ) (hΔ : Δ < 1) :
    quantumAveragingFactor η Δ = (1 - Δ)⁻¹ * penaltyGainFactor η (1 - Δ) := by
  have hω : 0 < 1 - Δ := sub_pos.mpr hΔ
  unfold quantumAveragingFactor penaltyGainFactor
  calc
    _ = Real.exp (-Real.log (1 - Δ) + (-Real.log (1 - Δ) / η)) := by
      congr 1
      ring
    _ = _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log hω]

#print axioms scalarModeGain_rescale_penalty
#print axioms quantumAveragingFactor_eq

end Journal.Gaussian
