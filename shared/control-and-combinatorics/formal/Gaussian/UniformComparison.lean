import Gaussian.UniformBound
import Gaussian.PhysicalLower
import SourceDecay.Actual
import ComparisonBound.Baseline

namespace Journal.Gaussian
open Journal.Posterior Journal.Comparison Journal.ComparisonBound Filter MeasureTheory
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {d : ℕ}

theorem ReceiverBound.static {p : NonSignalingPolicy d} {B : ℝ}
    (h : ReceiverBound p B) (σ : ℝ) :
    ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B := by
  have hs : MeasurableSet {s : Transcript d | ‖s.2.2 - s.1.2‖ ≤ B} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [staticLaw, Measure.ae_compProd_iff hs]
  exact ae_of_all _ (fun s => h s.1 s.2)

/-- Unscaled contribution retained after the likelihood comparison, including
the signed correction on the discarded part. -/
noncomputable def comparisonTerms (σ t : ℝ) (p : NonSignalingPolicy d) :=
  let a := affineSlope σ t
  let β := gain (a * σ)
  let h := observationScale t / 4
  let ε := t ^ (1/4 : ℝ)
  let μ := law σ p (shiftedAction a (clippedShift a h))
  (t / 2) * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) +
    (1 - ε) * (∫ s in retained a h, ‖centeredOffset β (clippedShift a h) s‖ ^ 2 ∂μ) +
    (∫ s in (retained a h)ᶜ, actualTailIncrement t a s ∂actualLaw σ p) +
    (∫ s in (retained a h)ᶜ, discardedCorrection a β s ∂μ)

theorem comparison_uniform (d : ℕ) (σ : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, FiniteActionMoments σ p →
      ReceiverBound p (clipRadius σ t) →
      comparisonTerms σ t p - δ * (t * rareMassScale σ t) ≤
        (policyCost σ t p).toReal - (affineValue d σ t).toReal := by
  have hn : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht,ht'⟩⟩
  filter_upwards [hn,(tendsto_order.mp (SourceDecay.sourceTailCost_tendsto d σ)).2 δ hδ]
    with t ht h
  intro p hm hb
  have hpos : 0 < t * rareMassScale σ t := by
    simpa only [firstGainScale,one_mul] using firstGainScale_pos (σ := σ) zero_lt_one ht.1 ht.2
  have ht' := ht.1
  have hcost := policyCost_affineValue_clipped_lower σ t (observationScale t / 4)
    (t ^ (1/4 : ℝ)) (clipRadius σ t) p ht.1.le
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (by positivity) hm (hb.static σ)
  exact (sub_le_sub_left ((div_lt_iff₀ hpos).mp h).le _).trans hcost

/-- Form of the two remaining upper bounds after the already verified
non-signalling construction and receiver clipping. -/
theorem fixedFive_of_bounded_upper
    (hd : ∀ σ : ℝ, 1/2 < σ → BoundedConverse (classicalFamily (d := 4)) σ
      (sphericalCodeNumber 4 (signalRadius σ) : ℝ))
    (hq : ∀ σ : ℝ, 1/2 < σ →
      ∃ p : Lenses.General.StrictCapData 1 (Real.arcsin (1 / signalRadius σ)),
        BoundedConverse (quantumFamily (d := 4)) σ (capRatio p)) :
    GaussianTrichotomyFixedFiveTarget := by
  apply fixedFive_of_two_upper_bounds
  · intro σ hs
    exact (classicalFirstGain_iff_upper 4 hs).mp (classicalUpper_of_bounded hs (hd σ hs))
  · intro σ hs
    obtain ⟨p,hp⟩ := hq σ hs
    exact ⟨p,quantumUpper_of_bounded hs (capRatio_pos p).le hp⟩

#print axioms comparison_uniform
#print axioms fixedFive_of_bounded_upper
end Journal.Gaussian
