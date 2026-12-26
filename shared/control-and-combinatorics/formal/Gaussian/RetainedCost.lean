import Gaussian.Retention

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison ComparisonBound Coarse Posterior
open scoped Topology InnerProductSpace

variable {d : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- Central and rare tracking are kept simultaneously on the physical cost scale. -/
noncomputable def retainedPenalty (σ t : ℝ) (p : NonSignalingPolicy d) (G : Set (Transcript d)) :=
  let a := affineSlope σ t
  (1 - t^(1/4:ℝ)) * keptTrackingSquare σ a (gain (a*σ)) (observationScale t/4) p +
    ∫ s in G, ‖s.2.1 - s.2.2‖^2 ∂actualLaw σ p

theorem outer_cost {σ γ η t : ℝ} {p : NonSignalingPolicy d} (hp : NearGain σ γ t p)
    (hi : InnerAbsorbed σ η t p) :
    let a := affineSlope σ t
    let h := observationScale t/4
    let β := gain (a*σ)
    let E := outerRare d σ η t
    (∫ s in E, tailEffort t a s ∂actualLaw σ p) +
      (∫ s in E, discardedCorrection a β s ∂clippedLaw σ a h p) ≤
      rareEffort σ t p + rareCorrection σ t p := by
  intro a h β E
  have he : innerRare d σ η t ⊆ Coarse.discarded d a h := inter_subset_left
  have hf := tailEffort_integrable σ t a p hp.moments
  have hu := correction_integrable_discarded hp
  have hi' := innerRare_measurable d σ η t
  dsimp only [E,outerRare]
  rw [setIntegral_sdiff hi' hf.restrict he,setIntegral_sdiff hi' hu he]
  unfold rareEffort rareCorrection
  unfold InnerAbsorbed at hi
  dsimp only [a,β,h] at hi ⊢
  linarith only [hi]

theorem retention_estimate (d : ℕ) {σ γ η δ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p → InnerAbsorbed σ η t p →
      ∀ G A : Set (Transcript d), MeasurableSet G → MeasurableSet A →
      G ⊆ outerRare d σ η t →
      (∀ s ∈ outerRare d σ η t, 0 < physicalPotential s → s ∉ G → s ∈ A) →
      (∫ s in A, ‖s.1.1‖^2 ∂actualLaw σ p) ≤ δ/3 * rareMassScale σ t →
      (affineValue d σ t).toReal - (policyCost σ t p).toReal + retainedPenalty σ t p G ≤
        t * (∫ s in G, physicalPotential s ∂actualLaw σ p) + δ * (t * rareMassScale σ t) := by
  have he : 0 < δ/3 := by positivity
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  filter_upwards [ht,comparison_retains d σ _ he,outer_correction d hs hγ hη he] with t ht hc ho
  intro p hp hi G A hG hA hg ha hA'
  have hm := hp.moments
  have h := hc p hm hp.bounded
  have h1 := outer_cost hp hi
  have he' : outerRare d σ η t ⊆ Coarse.discarded d (affineSlope σ t) (observationScale t/4) :=
    fun _ h => h.1
  have h2 := ho p hp _ he' (fun _ h => (mem_outerRare.mp h).2)
  have h3 := retain_potential ht hm hG hA hg ha
  have htV : Integrable (fun s => ‖s.2.1 - s.2.2‖^2) (actualLaw σ p) :=
    ((actual_memLp_outputs σ p hm).1.sub (actual_memLp_outputs σ p hm).2).integrable_norm_pow (by decide)
  have h4 : (∫ s in G, ‖s.2.1 - s.2.2‖^2 ∂actualLaw σ p) ≤
      discardedTrackingSquare σ (affineSlope σ t) (observationScale t/4) p :=
    setIntegral_mono_set htV.restrict (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => he' (hg h))
  unfold retainedPenalty
  dsimp only at h h1 h2 ⊢
  linarith only [h,h1,h2,h3,h4,mul_le_mul_of_nonneg_left hA' ht.le]

#print axioms retention_estimate
end Journal.Gaussian
