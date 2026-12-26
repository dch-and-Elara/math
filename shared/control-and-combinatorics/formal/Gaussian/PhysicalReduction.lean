import Gaussian.CentralTracking

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison Coarse Annulus Profitable
open scoped Topology ENNReal

set_option maxHeartbeats 600000

/-- Joint form of the retained-cost and central-window inequalities on the
original transcript. The window and its set of directions may depend on the
strategy. All constants are chosen before the strategy or any matrix size. -/
theorem physical_reduction (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ∃ η > (0 : ℝ), η < 1 ∧ ∃ ρ > (0 : ℝ), 1 < crossoverSlope σ-ρ ∧
      ∀ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1/8 → ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit,
        ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
        ∀ W : Set (Signal d), MeasurableSet W →
          W ⊆ radialAnnulus d (observationScale t) (crossoverSlope σ-ρ) (crossoverSlope σ+ρ) →
          let G := retainedEvent d σ η ε t
          (affineValue d σ t).toReal - (policyCost σ t p).toReal +
            (1-δ)*(centralReceiverSquare p W).toReal +
            (∫ s in G, ‖s.2.1-s.2.2‖^2 ∂actualLaw σ p) ≤
            t*(∫ s in G, physicalPotential s ∂actualLaw σ p) + δ*(t*rareMassScale σ t) := by
  obtain ⟨η,hη,hη',h⟩ := physical_retention d hs
  obtain ⟨ρ,hρ,hρ',hc⟩ := central_tracking d hs
  refine ⟨η,hη,hη',ρ,hρ,hρ',?_⟩
  intro γ hγ ε he he' δ hd
  filter_upwards [h γ hγ ε he he' _ (half_pos hd),hc γ hγ _ (half_pos hd)] with t ht ht'
  intro p hp W hW hS
  have hb := ht p hp
  have hc' := ht' p hp W hW hS
  dsimp only [retainedPenalty] at hb hc' ⊢
  have hn : 0 ≤ (centralReceiverSquare p W).toReal := ENNReal.toReal_nonneg
  linarith only [hb,hc',mul_nonneg hd.le hn]

#print axioms physical_reduction
end Journal.Gaussian
