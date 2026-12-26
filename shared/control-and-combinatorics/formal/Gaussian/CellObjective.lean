import Cell.Certificate
import Gaussian.ClassicalTarget

namespace Journal.Gaussian

open Journal

set_option maxRecDepth 4096

/-- The unnormalized objective for all 120 directions, with weights evaluated
on the actual state and projections, using a common source bin and height. -/
noncomputable def cellObjective (σ m z : ℝ) : ℝ :=
  ∑ i : Fin 120, steeringModeGain (signalRadius σ) (rareSlope σ)
    (effortCoefficient σ) (crossoverPower σ) (crossoverConstant σ)
    (Cell.substate i).trace (Cell.receiver * Cell.projection i).trace m z

theorem weight_of_cell (a : ℝ) :
    120 * steeringWeight a Cell.activationWeight Cell.receiverWeight =
    Cell.totalSteering a := by
  rw [Cell.totalSteering_formula, steeringWeight, Real.exp_sub,
    Real.rpow_def_of_pos Cell.activationWeight_pos, Real.rpow_def_of_pos Cell.receiverWeight_pos,
    mul_comm (a - 1), mul_comm (a - 2)]

theorem cell_objective_rescale {σ m z : ℝ} (hσ : 1/2 < σ) (hm : 0 < m) :
    let γ := steeringWeight (signalRadius σ) Cell.activationWeight Cell.receiverWeight
    cellObjective σ (γ * m / Cell.activationWeight)
        (z - effortCoefficient σ * Real.log (γ / Cell.activationWeight)) =
      Cell.totalSteering (signalRadius σ) * gaussianScalarGain σ m z := by
  let γ := steeringWeight (signalRadius σ) Cell.activationWeight Cell.receiverWeight
  have h := steeringModeGain_rescale (K := crossoverConstant σ) (β := Cell.receiverWeight) (z := z)
    (rareSlope_pos hσ) Cell.activationWeight_pos hm (effort_radius_identity hσ)
    (crossover_power_identity hσ)
  simp only [cellObjective, Cell.substate_trace, Cell.receiver_projection_trace, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h, ← mul_assoc, weight_of_cell]
  rfl

/-- The realized 120-mode *objective* strictly exceeds 24 scalar optima.
This finite claim does not yet turn the objective into an asymptotic policy cost. -/
theorem cell_objective_strict :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀,
      Cell.SteeringCertificate (signalRadius σ) ∧
      ∃ m > 0, ∃ z, 24 * gaussianScalarMaximum σ < cellObjective σ m z := by
  obtain ⟨s, hs, h⟩ := Cell.cell_steering_for_large_sigma
  refine ⟨s, hs, fun σ hσ => ?_⟩
  have hp := hs.trans hσ
  have hc : Cell.SteeringCertificate (signalRadius σ) := h σ hσ
  obtain ⟨hpositive,m,hm,z,hz⟩ := gaussianScalarMaximum_spec hp
  let γ := steeringWeight (signalRadius σ) Cell.activationWeight Cell.receiverWeight
  refine ⟨hc, γ * m / Cell.activationWeight,
    div_pos (mul_pos (steeringWeight_pos _ _ _) hm) Cell.activationWeight_pos,
    z - effortCoefficient σ * Real.log (γ / Cell.activationWeight), ?_⟩
  rw [cell_objective_rescale hp hm, hz]
  have hw : (24 : ℝ) < Cell.totalSteering (signalRadius σ) := hc.strict_weight
  exact mul_lt_mul_of_pos_right hw hpositive

#print axioms cell_objective_strict
end Journal.Gaussian

