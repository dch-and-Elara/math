import Gaussian.MassLower
import Exclusion.Uniform

namespace Journal.Gaussian
open Comparison ComparisonBound Coarse Exclusion Filter MeasureTheory Posterior
open scoped Topology ENNReal

variable {d : ℕ}
set_option maxHeartbeats 600000

theorem discardedProbability_eq (σ t : ℝ) (p : NonSignalingPolicy d) :
    discardedProbability σ t p = discardMass σ (1/4) t (affineSlope σ t) p :=
  discardedProbability_sender σ t p

theorem CoarseBounds.budget {σ γ K t : ℝ} {p : NonSignalingPolicy d} (hp : NearGain σ γ t p)
    (h : CoarseBounds σ K t p) :
    CoarseBudget σ (1/4) t (affineSlope σ t) (gain (affineSlope σ t * σ)) K p := by
  let a := affineSlope σ t
  let β := gain (a * σ)
  let b := observationScale t / 4
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have he : 1/4 * observationScale t = b := by unfold b; ring
  have ht := h.tracking
  have hs := h.sender
  dsimp only at ht hs
  have hn : 0 ≤ discardedSenderSquare σ a b p := integral_nonneg (fun _ => sq_nonneg _)
  have hn' : 0 ≤ discardedTrackingSquare σ a b p := integral_nonneg (fun _ => sq_nonneg _)
  have hn'' : 0 ≤ keptTrackingSquare σ a β b p := integral_nonneg (fun _ => sq_nonneg _)
  have hr := (receiverOffset_moments_of_static_bound σ a β b _ p hb (hp.bounded.static σ)).1
  constructor
  · rw [he,← discardedProbability_eq,Localization.senderEnergy_eq_integral _ _ _ _ hb]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hn).trans hs)
  · rw [he,← discardedProbability_eq,Localization.retainedTracking_eq_integral _ _ _ _ _ hb hr]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hn').trans ht)
  · rw [he,← discardedProbability_eq,discardedTracking_eq _ _ _ _ hp.moments]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left hn'').trans ht)

/-- Resolve the small-slope and polynomial-mass hypotheses for any test
which can use the uniform coarse bounds. -/
theorem near_localization (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ K > (0 : ℝ), ∀ a₀ > (0 : ℝ), ∀ b₀ > (0 : ℝ),
      ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let β := gain (a * σ)
      |a| ≤ a₀ ∧ 0 ≤ β ∧ β ≤ b₀ ∧
        t ^ (rareSlope σ ^ 2 + 1) ≤ discardMass σ (1/4) t a p ∧
        CoarseBudget σ (1/4) t a β K p := by
  obtain ⟨K,hK,hb⟩ := near_bounds d σ γ hγ
  refine ⟨K,hK,fun a₀ ha b₀ hb₀ => ?_⟩
  have ha' := (affineSlope_zero_limit σ).abs
  rw [abs_zero] at ha'
  filter_upwards [hb,near_power_lower d σ γ hγ zero_lt_one,(tendsto_order.mp ha').2 a₀ ha,
    (tendsto_order.mp (affineGain_zero_limit σ)).2 b₀ hb₀] with t ht hq hs hs'
  intro p hp
  have hq' := hq p hp
  rw [discardedProbability_eq] at hq'
  exact ⟨hs.le,div_nonneg (sq_nonneg _) (variance_pos _).le,hs'.le,hq',(ht p hp).budget hp⟩

#print axioms near_localization
end Journal.Gaussian
