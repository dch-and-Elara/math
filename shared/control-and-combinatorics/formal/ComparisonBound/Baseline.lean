import ComparisonBound.Physical
import Gaussian.Stationary
import LinearControl.Value

namespace Journal.ComparisonBound

open Journal.Gaussian Journal.Comparison Journal.Posterior Journal.LinearControl MeasureTheory Set

variable {d : ℕ}

theorem stationary_at_minimizer (σ t : ℝ) (ht : 0 ≤ t) :
    t * (affineSlope σ t - 1) + (1 - gain (affineSlope σ t * σ)) ^ 2 * affineSlope σ t = 0 :=
  Journal.Gaussian.affineSlope_stationary σ ht

theorem affinePolicy_cost_eq_affineValue (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    policyCost σ t (affinePolicy d (affineSlope σ t) (gain (affineSlope σ t * σ))).toNonSignaling =
      affineValue d σ t := by
  have he (a : ℝ) : affinePolicy d a (gain (a * σ)) = (slopeAffinePolicy d σ a).toDeterministic := by
    have hb : gain (a * σ) = decoderSlope σ a := by
      simp only [gain, variance, decoderSlope, mul_pow, mul_comm (a ^ 2) (σ ^ 2)]
    simp [affinePolicy, slopeAffinePolicy, AffinePolicy.toDeterministic, hb]
  rw [he, affineSlope_policy_attains d σ t ht]

private theorem senderSource_memLp (σ : ℝ) (p : NonSignalingPolicy d) :
    MemLp (Prod.fst : SenderMark d → Signal d) 2 (senderLaw σ p) := by
  have hx := source_memLp_two d σ
  rw [← senderLaw_map_source σ p] at hx
  exact hx.comp_of_map measurable_fst.aemeasurable

theorem receiverOffset_moments_of_static_bound (σ a β h B : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    MemLp (receiverOffset β) 2 (law σ p (shiftedAction a (clippedShift a h))) ∧
      MemLp (receiverOffset β) 2 (law σ p (affineAction a)) := by
  have hbound (c : SenderMark d → Signal d) : ∀ᵐ s ∂law σ p c, ‖s.2.2 - s.1.2‖ ≤ B :=
    (withDensity_absolutelyContinuous _ _).ae_le hB
  have hx := (senderSource_memLp σ p).const_smul a
  exact ⟨law_memLp_receiverOffset_of_observation_bound σ β B p
    (measurable_shiftedAction a (measurable_clippedShift a h)) (hx.add (law_memLp_clippedShift σ a h p hh))
    (hbound _), law_memLp_receiverOffset_of_observation_bound σ β B p (measurable_affineAction a) hx (hbound _)⟩

/-- The physical clipping estimate at the actual affine optimum. A static
receiver clipping bound supplies both comparison receiver moment conditions. -/
theorem policyCost_affineValue_clipped_lower (σ t h ε B : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hε : 0 < ε) (hmom : FiniteActionMoments σ p)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    let a := affineSlope σ t
    let β := gain (a * σ)
    (t / 2) * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) +
      (1 - ε) * (∫ s in retained a h, ‖centeredOffset β (clippedShift a h) s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h))) +
      (∫ s in (retained a h)ᶜ, actualTailIncrement t a s ∂actualLaw σ p) +
      (∫ s in (retained a h)ᶜ, discardedCorrection a β s ∂law σ p (shiftedAction a (clippedShift a h))) -
      sourceTailCost d σ t a β h ε ≤ (policyCost σ t p).toReal - (affineValue d σ t).toReal := by
  dsimp only
  rw [← affinePolicy_cost_eq_affineValue d σ t ht]
  obtain ⟨hr, hr₀⟩ := receiverOffset_moments_of_static_bound σ (affineSlope σ t)
    (gain (affineSlope σ t * σ)) h B p hh hB
  exact policyCost_clipped_lower σ t _ _ h ε p rfl (stationary_at_minimizer σ t ht) ht hh hε hmom hr hr₀

#print axioms stationary_at_minimizer
#print axioms policyCost_affineValue_clipped_lower

end Journal.ComparisonBound
