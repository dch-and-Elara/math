import Cell.LocalState

namespace Journal.Cell

open Matrix
open scoped Matrix

set_option maxRecDepth 4096

/-- The physical leading radius of r2 §1 and §7.1. -/
noncomputable def physicalRadius (σ : ℝ) : ℝ := 8 * σ ^ 2 / (4 * σ ^ 2 - 1)

theorem physicalRadius_eventually_right {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ ∀ σ > σ₀,
      2 < physicalRadius σ ∧ physicalRadius σ < 2 + δ := by
  refine ⟨1 + 1 / δ, by linarith [one_div_pos.mpr hδ], ?_⟩
  intro σ hσ
  have hσ1 : 1 < σ := by linarith [one_div_pos.mpr hδ]
  have hden : 0 < 4 * σ ^ 2 - 1 := by nlinarith [sq_nonneg (σ - 1)]
  have hform : physicalRadius σ = 2 + 2 / (4 * σ ^ 2 - 1) := by
    unfold physicalRadius
    apply (div_eq_iff hden.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hprod : 1 < (σ - 1) * δ := (div_lt_iff₀ hδ).mp (by linarith)
  have hsmall : 2 * (σ - 1) < 4 * σ ^ 2 - 1 := by nlinarith [sq_nonneg (σ - 1)]
  have hlarge : 2 < δ * (4 * σ ^ 2 - 1) := by
    nlinarith only [hprod, mul_lt_mul_of_pos_left hsmall hδ]
  rw [hform]
  exact ⟨by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hden],
    by linarith [(div_lt_iff₀ hden).mpr hlarge]⟩

/-- All the finite witnesses for r2 §7.2–7.3, at the physical radius `a`. -/
structure SteeringCertificate (a : ℝ) : Prop where
  distinct : Function.Injective direction
  unit : ∀ i, (direction i).dot (direction i) = 1
  conflict_rule : ∀ i j, i ≠ j → (StrictConflict a i j ↔ (direction i).dot (direction j) = φ / 2)
  state_posDef : receiver.PosDef
  state_trace : receiver.trace = 1
  purification_rank : amplitude.rank = 5
  purification_reduced : amplitudeᵀ * amplitude = receiver
  projections : ∀ i, (projection i).IsHermitian ∧
    projection i * projection i = projection i ∧ (projection i).rank = 1
  conflict_orthogonal : ∀ i j, StrictConflict a i j → projection i * projection j = 0
  substates : ∀ i, (substate i).PosSemidef ∧ (receiver - substate i).PosSemidef ∧
    projection i * substate i = substate i ∧ substate i * projection i = substate i
  sender_measurement : ∀ i, (activationEffect i).PosSemidef ∧
    (1 - activationEffect i).PosSemidef ∧ amplitude * (activationEffect i)ᵀ * amplitude = substate i
  weights : ∀ i, 0 < (substate i).trace ∧ (substate i).trace ≤ (receiver * projection i).trace ∧
    (receiver * projection i).trace ≤ 1
  strict_weight : 24 < totalSteering a

/-- The unconditioned finite-dimensional steering result of r2 §7.2–7.3.
    The vectors, shared state and measurement are fixed as the radius varies. -/
theorem cell_steering :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 2 < a → a < 2 + δ → SteeringCertificate a := by
  obtain ⟨δ, hδ, hw⟩ := strictSteering_neighborhood
  refine ⟨δ, hδ, fun a ha hb => ?_⟩
  obtain ⟨hcap, hconflict, hweight⟩ := hw a ha hb
  exact {
    distinct := direction_injective
    unit := direction_unit
    conflict_rule := fun _ _ h => strictConflict_iff ha hcap h
    state_posDef := receiver_posDef
    state_trace := receiver_trace
    purification_rank := amplitude_rank
    purification_reduced := amplitude_reduced_state
    projections := fun i => ⟨(projection_psd i).isHermitian, projection_idempotent i, projection_rank i⟩
    conflict_orthogonal := hconflict
    substates := fun i => ⟨substate_psd i, substate_dominated i, projection_fixes_substate i⟩
    sender_measurement := activation_measurement
    weights := fun i => by rw [substate_trace, receiver_projection_trace]; exact weights_order
    strict_weight := hweight }

/-- The same certificate at each sufficiently large fixed Gaussian source scale. -/
theorem cell_steering_for_large_sigma :
    ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ ∀ σ > σ₀, SteeringCertificate (physicalRadius σ) := by
  obtain ⟨δ, hδ, hc⟩ := cell_steering
  obtain ⟨σ₀, hσ₀, hr⟩ := physicalRadius_eventually_right hδ
  exact ⟨σ₀, hσ₀, fun σ hσ => hc _ (hr σ hσ).1 (hr σ hσ).2⟩

#print axioms physicalRadius_eventually_right
#print axioms cell_steering
#print axioms cell_steering_for_large_sigma

end Journal.Cell
