import Gaussian.NearGain

namespace Journal.Gaussian
open Coarse Comparison ComparisonBound Posterior MeasureTheory Filter

variable {d : ℕ}
set_option maxHeartbeats 600000

noncomputable def rareEffort (σ t : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ s in Coarse.discarded d (affineSlope σ t) (observationScale t/4),
    tailEffort t (affineSlope σ t) s ∂actualLaw σ p

noncomputable def rareCorrection (σ t : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  let a := affineSlope σ t
  let h := observationScale t/4
  ∫ s in Coarse.discarded d a h, discardedCorrection a (gain (a*σ)) s ∂clippedLaw σ a h p

theorem comparison_split (σ t : ℝ) (p : NonSignalingPolicy d) (hm : FiniteActionMoments σ p) :
    let a := affineSlope σ t
    let h := observationScale t/4
    let β := gain (a*σ)
    comparisonTerms σ t p =
      t/2 * keptSenderSquare σ a h p + (1 - t^(1/4:ℝ)) * keptTrackingSquare σ a β h p +
      (rareEffort σ t p + discardedTrackingSquare σ a h p) + rareCorrection σ t p := by
  let a := affineSlope σ t
  let h := observationScale t/4
  let D := Coarse.discarded d a h
  have htV : Integrable (fun s => ‖s.2.1 - s.2.2‖^2) (actualLaw σ p) :=
    ((actual_memLp_outputs σ p hm).1.sub (actual_memLp_outputs σ p hm).2).integrable_norm_pow (by decide)
  have e : (∫ s in D, actualTailIncrement t a s ∂actualLaw σ p) =
      rareEffort σ t p + discardedTrackingSquare σ a h p :=
    integral_add (tailEffort_integrable σ t a p hm).restrict htV.restrict
  unfold comparisonTerms
  dsimp only
  rw [show (∫ s in (retained a h)ᶜ, actualTailIncrement t a s ∂actualLaw σ p) = _ from e]
  rfl

theorem comparison_retains (d : ℕ) (σ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, FiniteActionMoments σ p →
      ReceiverBound p (clipRadius σ t) →
      let a := affineSlope σ t
      let h := observationScale t/4
      let β := gain (a*σ)
      (affineValue d σ t).toReal - (policyCost σ t p).toReal +
        (1 - t^(1/4:ℝ)) * keptTrackingSquare σ a β h p + discardedTrackingSquare σ a h p +
        rareEffort σ t p + rareCorrection σ t p ≤ δ * (t*rareMassScale σ t) := by
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ h _ => h⟩
  filter_upwards [comparison_uniform d σ δ hδ,ht] with t hc ht
  intro p hm hb
  have h := hc p hm hb
  rw [comparison_split σ t p hm] at h
  have hn : 0 ≤ keptSenderSquare σ (affineSlope σ t) (observationScale t/4) p :=
    integral_nonneg (fun _ => sq_nonneg _)
  dsimp only at h ⊢
  linarith only [h,mul_nonneg ht.le hn]

theorem near_effort_correction (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      rareEffort σ t p + rareCorrection σ t p ≤ 0 := by
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ h h' => ⟨h,h'⟩⟩
  filter_upwards [comparison_retains d σ γ hγ,ht] with t hc ht
  intro p hp
  have h := hc p hp.moments hp.bounded
  dsimp only at h
  have h₁ : 0 ≤ keptTrackingSquare σ (affineSlope σ t) (gain (affineSlope σ t * σ))
      (observationScale t/4) p := integral_nonneg (fun _ => sq_nonneg _)
  have h₂ : 0 ≤ discardedTrackingSquare σ (affineSlope σ t) (observationScale t/4) p :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he : t ^ (1/4:ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
  linarith only [h,hp.improves,h₂,mul_nonneg (sub_nonneg.mpr he) h₁]

#print axioms comparison_retains
#print axioms near_effort_correction
end Journal.Gaussian
