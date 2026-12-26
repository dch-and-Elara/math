import Gaussian.RetainedCost
import InnerCorrection.Absorption
import Profitable.Retain

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison Coarse Posterior Profitable
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000

/-- The retained physical inequality, with a fixed arbitrarily small radial tolerance.
The sender set depends only on the observed source and the sender's own action. -/
theorem physical_retention (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ∃ η > (0 : ℝ), η < 1 ∧ ∀ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1/8 →
      ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
        let G := retainedEvent d σ η ε t
        (affineValue d σ t).toReal - (policyCost σ t p).toReal + retainedPenalty σ t p G ≤
          t * (∫ s in G, physicalPotential s ∂actualLaw σ p) + δ * (t * rareMassScale σ t) := by
  obtain ⟨η₀,hη₀,hi⟩ := InnerCorrection.near_inner_effort_add_correction_nonneg d σ
  let η := min η₀ (1/2)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  refine ⟨η,hη,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro γ hγ ε hε hε₁ δ hδ
  filter_upwards [hi,retention_estimate d hs hγ hη hδ,
    eventually_exceptional_source_square_le d hs hγ hη hε hε₁ (show 0 < δ/3 by positivity)]
    with t hi he ha
  intro p hp G
  exact he p hp (hi γ p hp η hη (min_le_left _ _)) G (exceptionalEvent d σ η ε t)
    (retainedEvent_measurable _ _ _ _ _) (exceptionalEvent_measurable _ _ _ _ _)
    (fun _ h => by
      have h' := mem_profitableEvent.mp (mem_retainedEvent.mp h).1
      exact mem_outerRare.mpr ⟨h'.1,h'.2.1⟩)
    (fun s hm hu hG => by
      obtain ⟨hd,hx⟩ := mem_outerRare.mp hm
      have heq : physicalPotential s = effortPotential (senderMark s) :=
        Replacement.zeroGain_eq_inner s.2.1 s.1.1
      rw [heq] at hu
      exact ⟨mem_profitableEvent.mpr ⟨hd,hx,hu⟩,hG⟩)
    (ha p hp)

#print axioms physical_retention
end Journal.Gaussian
