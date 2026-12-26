import Gaussian.Crossing
import Gaussian.LocalBudget
import Exclusion.Compact

namespace Journal.Gaussian
open Coarse Comparison Filter Exclusion MeasureTheory
open scoped Topology

variable {d : ℕ}
set_option maxHeartbeats 500000

noncomputable def rarePairEvent (σ t : ℝ) (F : Set (SenderMark d)) : Set (Transcript d) :=
  Coarse.discarded d (affineSlope σ t) (observationScale t / 4) ∩
  (scaledPair (observationScale t) ∘ senderMark) ⁻¹' F

theorem measurableSet_rarePairEvent {F : Set (SenderMark d)} (h : MeasurableSet F) (σ t : ℝ) :
    MeasurableSet (rarePairEvent σ t F) :=
  by
    unfold rarePairEvent
    exact (measurableSet_discarded _ _).inter (h.preimage (by unfold scaledPair; fun_prop))

/-- Compact exclusion, specialized to the true affine benchmark and physical law. -/
theorem compact_exclusion {σ γ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    {F : Set (SenderMark d)} (hF : IsCompact F)
    (hbad : ∀ m ∈ F, 0 < ‖m.1‖ ∧ 0 < ‖m.2‖ ∧ ‖m.2‖ < criticalHeight σ ‖m.1‖) :
    ∃ v > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      (actualLaw σ p).real (rarePairEvent σ t F) ≤ discardedProbability σ t p * t ^ v := by
  obtain ⟨K,hK,h⟩ := near_localization d σ γ hγ
  obtain ⟨v,hv,a₀,ha,b₀,hb,hex⟩ := eventually_compact_discarded_mass_le σ (1/4) K
    (rareSlope σ ^ 2 + 1) (by linarith) (by norm_num) hK.le (by positivity) hF hbad
  refine ⟨v,hv,?_⟩
  filter_upwards [h a₀ ha b₀ hb,hex] with t ht he
  intro p hp
  obtain ⟨ha',hb₁,hb₂,hq,hc⟩ := ht p hp
  have hex' := he _ _ p ha' hb₁ hb₂ (Or.inr hq) hc
  rw [discardedOnMass_eq_actual _ _ _ _ _ hF.measurableSet,← discardedProbability_eq,
    show 1/4 * observationScale t = observationScale t / 4 by ring] at hex'
  exact hex'

theorem subcritical_mass (d : ℕ) {σ γ η ε : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ v > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      (actualLaw σ p).real (rarePairEvent σ t (subcriticalPairs d σ η ε)) ≤
        discardedProbability σ t p * t ^ v :=
  compact_exclusion hs hγ (subcritical_compact _ _ _ _) fun _ hm => subcritical_bad hs hη hε hm

#print axioms compact_exclusion
#print axioms subcritical_mass
end Journal.Gaussian
