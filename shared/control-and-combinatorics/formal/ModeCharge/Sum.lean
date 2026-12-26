import Window.Physical
import WindowSeparation.Tracking
import ClassicalSets.Source
import Annulus.Real

namespace Journal.ModeCharge

open Gaussian Comparison Coarse Concentration Window Annulus MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

variable {d : ℕ} {ι : Type*}

set_option maxHeartbeats 900000

/-- A window can only reduce the tracking charged on a source event. -/
theorem rareTrackingOn_le_sourceTracking (σ : ℝ) (p : DeterministicPolicy d)
    (S W : Set (Signal d)) :
    rareTrackingOn σ p S W ≤ sourceTracking σ p S :=
  lintegral_mono_set fun _ hs => hs.1

theorem sourceTracking_ne_top (σ : ℝ) (p : DeterministicPolicy d)
    (hm : FiniteActionMoments σ p.toNonSignaling) (S : Set (Signal d)) :
    sourceTracking σ p S ≠ ⊤ := by
  have hi : Integrable (fun s : Transcript d => ‖s.2.1 - s.2.2‖ ^ 2) (actualLaw σ p.toNonSignaling) :=
    ((actual_memLp_outputs σ p.toNonSignaling hm).1.sub
      (actual_memLp_outputs σ p.toNonSignaling hm).2).integrable_norm_pow (by decide : 2 ≠ 0)
  unfold sourceTracking
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

theorem rareTrackingOn_ne_top (σ : ℝ) (p : DeterministicPolicy d)
    (hm : FiniteActionMoments σ p.toNonSignaling) (S W : Set (Signal d)) :
    rareTrackingOn σ p S W ≠ ⊤ :=
  ne_top_of_le_ne_top (sourceTracking_ne_top σ p hm S) (rareTrackingOn_le_sourceTracking σ p S W)

/-- Disjoint source pieces charge each source input at most once. -/
theorem sum_rareTrackingOn_le_sourceTracking [Fintype ι] (σ : ℝ) (p : DeterministicPolicy d)
    {S : Set (Signal d)} (A W : ι → Set (Signal d))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hsub : (⋃ i, A i) ⊆ S) :
    (∑ i, rareTrackingOn σ p (A i) (W i)) ≤ sourceTracking σ p S := by
  have hsum := sourceTracking_biUnion σ p Finset.univ A (fun i _ => hA i)
    (fun i _ j _ hij => hdis hij)
  simp only [Finset.mem_univ, iUnion_true] at hsum
  calc
    _ ≤ ∑ i, sourceTracking σ p (A i) :=
      Finset.sum_le_sum fun i _ => rareTrackingOn_le_sourceTracking σ p (A i) (W i)
    _ = sourceTracking σ p (⋃ i, A i) := hsum.symm
    _ ≤ _ := sourceTracking_mono σ p hsub

/-- The rare charge on the real cost scale. -/
theorem sum_rareTrackingOn_toReal_le [Fintype ι] (σ : ℝ) (p : DeterministicPolicy d)
    (hm : FiniteActionMoments σ p.toNonSignaling) {S : Set (Signal d)} (A W : ι → Set (Signal d))
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hsub : (⋃ i, A i) ⊆ S) :
    (∑ i, (rareTrackingOn σ p (A i) (W i)).toReal) ≤ (sourceTracking σ p S).toReal := by
  rw [← ENNReal.toReal_sum (fun i _ => rareTrackingOn_ne_top σ p hm (A i) (W i))]
  exact ENNReal.toReal_mono (sourceTracking_ne_top σ p hm S)
    (sum_rareTrackingOn_le_sourceTracking σ p A W hA hdis hsub)

private theorem receiverKernel_deterministic (p : DeterministicPolicy d) (y : Signal d) :
    receiverKernel p.toNonSignaling y = Measure.dirac (p.receiver y) := by
  rw [receiverKernel_apply p.toNonSignaling 0 y]
  simp [DeterministicPolicy.toNonSignaling, Kernel.deterministic_apply, Measure.map_dirac' measurable_snd]

/-- A deterministic receiver has the same central charge in the window
and annulus representations. -/
theorem centralTrackingOn_eq_centralReceiverSquare (p : DeterministicPolicy d) (W : Set (Signal d)) :
    centralTrackingOn p W = centralReceiverSquare p.toNonSignaling W := by
  unfold centralTrackingOn centralReceiverSquare
  refine lintegral_congr fun y => ?_
  rw [receiverKernel_deterministic, lintegral_dirac]
  rfl

/-- Finiteness of the central receiver charge on a bounded window, before
specializing the physical receiver to a deterministic action. -/
theorem centralReceiverSquare_ne_top (p : NonSignalingPolicy d) {B r : ℝ}
    (hB : ReceiverBound p B) {W : Set (Signal d)} (hW : MeasurableSet W)
    (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    centralReceiverSquare p W ≠ ⊤ := by
  let μ := (zeroLaw 1 p).restrict (observationWindow W)
  let : IsProbabilityMeasure (zeroLaw 1 p) := law_probability 1 p (measurable_affineAction 0)
  have hac : zeroLaw 1 p ≪ Comparison.staticLaw 1 p := withDensity_absolutelyContinuous _ _
  have hcap : ∀ᵐ s ∂μ, ‖s.2.2 - s.1.2‖ ≤ B :=
    ae_restrict_of_ae (hac.ae_le (hB.static 1))
  have hw : ∀ᵐ s ∂μ, s.1.2 ∈ W := ae_restrict_mem (measurableSet_observationWindow hW)
  rw [centralReceiverSquare_eq_reference 1 p hW]
  change (∫⁻ s : Transcript d, ENNReal.ofReal (‖s.2.2‖ ^ 2) ∂μ) ≠ ⊤
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal ((B + r) ^ 2) * μ univ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
  rw [← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hcap, hw] with s hs hy
  have hnorm := norm_add_le (s.2.2 - s.1.2) s.1.2
  rw [sub_add_cancel] at hnorm
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (add_le_add hs (hr _ hy))) 2)

theorem centralTrackingOn_ne_top (p : DeterministicPolicy d) {B r : ℝ}
    (hB : ReceiverBound p.toNonSignaling B) {W : Set (Signal d)}
    (hW : MeasurableSet W) (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    centralTrackingOn p W ≠ ⊤ := by
  rw [centralTrackingOn_eq_centralReceiverSquare]
  exact centralReceiverSquare_ne_top _ hB hW hr

theorem centralReceiverSquare_iUnion_ne_top [Fintype ι] (p : DeterministicPolicy d) {B r : ℝ}
    (hB : ReceiverBound p.toNonSignaling B) (W : ι → Set (Signal d))
    (hW : ∀ i, MeasurableSet (W i)) (hr : ∀ i, ∀ y ∈ W i, ‖y‖ ≤ r) :
    centralReceiverSquare p.toNonSignaling (⋃ i, W i) ≠ ⊤ := by
  exact centralReceiverSquare_ne_top p.toNonSignaling hB (MeasurableSet.iUnion hW) (fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hr i y hi)

theorem sum_centralTrackingOn_eq_centralReceiverSquare [Fintype ι] (p : DeterministicPolicy d)
    (W : ι → Set (Signal d)) (hW : ∀ i, MeasurableSet (W i))
    (hdis : Pairwise fun i j => Disjoint (W i) (W j)) :
    (∑ i, centralTrackingOn p (W i)) = centralReceiverSquare p.toNonSignaling (⋃ i, W i) := by
  rw [← centralTrackingOn_eq_centralReceiverSquare]
  unfold centralTrackingOn
  rw [lintegral_iUnion hW hdis, tsum_fintype]

/-- The central charge on the real cost scale counts each observation in
the union of the disjoint windows exactly once. -/
theorem sum_centralTrackingOn_toReal_eq [Fintype ι] (p : DeterministicPolicy d) {B r : ℝ}
    (hB : ReceiverBound p.toNonSignaling B) (W : ι → Set (Signal d))
    (hW : ∀ i, MeasurableSet (W i)) (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (hr : ∀ i, ∀ y ∈ W i, ‖y‖ ≤ r) :
    (∑ i, (centralTrackingOn p (W i)).toReal) =
      (centralReceiverSquare p.toNonSignaling (⋃ i, W i)).toReal := by
  rw [← ENNReal.toReal_sum (fun i _ => centralTrackingOn_ne_top p hB (hW i) (hr i)),
    sum_centralTrackingOn_eq_centralReceiverSquare p W hW hdis]

end Journal.ModeCharge
