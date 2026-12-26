import Concentration.Variance

namespace Journal.Concentration

open Gaussian MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- Push forward the Gaussian source restricted to one measurable component. -/
def signalMeasure (σ : ℝ) (p : DeterministicPolicy d) (S : Set (Signal d)) : Measure (Signal d) :=
  ((sourceLaw d σ).restrict S).map p.sender

instance (σ : ℝ) (p : DeterministicPolicy d) (S : Set (Signal d)) :
    IsFiniteMeasure (signalMeasure σ p S) := by
  unfold signalMeasure
  infer_instance

/-- Tracking cost on the source event, under the physical transcript law. -/
def sourceTracking (σ : ℝ) (p : DeterministicPolicy d) (S : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ q : Transcript d in {q | q.1.1 ∈ S},
    ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂actualLaw σ p.toNonSignaling

theorem sourceTracking_eq (σ : ℝ) (p : DeterministicPolicy d) {S : Set (Signal d)}
    (hS : MeasurableSet S) :
    sourceTracking σ p S = trackingRisk (signalMeasure σ p S) p.receiver := by
  let W : Set (Transcript d) := {q | q.1.1 ∈ S}
  let f : Transcript d → ℝ≥0∞ := fun q => ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2)
  have hW : MeasurableSet W := hS.preimage (measurable_fst.comp measurable_fst)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ q in W, f q ∂actualLaw σ p.toNonSignaling) = _
  rw [← lintegral_indicator hW, p.actualLaw_lintegral σ (hf.indicator hW)]
  have hpt (x : Signal d) :
      (∫⁻ y, noiseLikelihood (y - p.sender x) *
        W.indicator f ((x, y), (p.sender x, p.receiver y)) ∂volume) =
        S.indicator (fun x => ∫⁻ y, ClassicalAchieve.atom y (p.sender x) (p.receiver y) ∂volume) x := by
    by_cases hx : x ∈ S
    · have hw (y : Signal d) : ((x, y), (p.sender x, p.receiver y)) ∈ W := hx
      simp only [indicator_of_mem (hw _), indicator_of_mem hx]
      rfl
    · have hw (y : Signal d) : ((x, y), (p.sender x, p.receiver y)) ∉ W := hx
      simp only [indicator_of_notMem (hw _), mul_zero, lintegral_zero, indicator_of_notMem hx]
  simp_rw [hpt]
  rw [lintegral_indicator hS, lintegral_lintegral_swap]
  · unfold trackingRisk signalMeasure
    refine lintegral_congr fun y => ?_
    have hAtom : Measurable (fun u => ClassicalAchieve.atom y u (p.receiver y)) :=
      ClassicalAchieve.atom_measurable measurable_const measurable_id measurable_const
    exact (lintegral_map hAtom p.sender_measurable).symm
  · exact (ClassicalAchieve.atom_measurable measurable_snd (p.sender_measurable.comp measurable_fst)
      (p.receiver_measurable.comp measurable_snd)).aemeasurable

theorem signalMeasure_ae_mem_closedBall {σ : ℝ} {p : DeterministicPolicy d} {S : Set (Signal d)}
    {c : Signal d} {r : ℝ}
    (hball : ∀ᵐ x ∂(sourceLaw d σ).restrict S, p.sender x ∈ closedBall c r) :
    ∀ᵐ u ∂signalMeasure σ p S, u ∈ closedBall c r :=
  (ae_map_iff p.sender_measurable.aemeasurable measurableSet_closedBall).2 hball

theorem scatter_le_sourceTracking {σ : ℝ} {p : DeterministicPolicy d} {S : Set (Signal d)}
    (hS : MeasurableSet S) {c : Signal d} {r : ℝ}
    (hball : ∀ᵐ x ∂(sourceLaw d σ).restrict S, p.sender x ∈ closedBall c r) :
    ENNReal.ofReal (ballConstant d * Real.exp (-(r + 1) ^ 2 / 2) * scatter (signalMeasure σ p S)) ≤
      sourceTracking σ p S := by
  rw [sourceTracking_eq σ p hS]
  exact scatter_le_trackingRisk _ _ (signalMeasure_ae_mem_closedBall hball)

/-- The actual set of source inputs removed from the component. -/
def farSource (σ : ℝ) (p : DeterministicPolicy d) (S : Set (Signal d)) (a : ℝ) : Set (Signal d) :=
  S ∩ p.sender ⁻¹' far (signalMeasure σ p S) a

theorem farSource_measurable {σ : ℝ} {p : DeterministicPolicy d} {S : Set (Signal d)}
    (hS : MeasurableSet S) (a : ℝ) : MeasurableSet (farSource σ p S a) :=
  hS.inter ((far_measurable _ _).preimage p.sender_measurable)

theorem farSource_mass_eq (σ : ℝ) (p : DeterministicPolicy d) (S : Set (Signal d)) (a : ℝ) :
    (sourceLaw d σ).real (farSource σ p S a) = (signalMeasure σ p S).real (far (signalMeasure σ p S) a) := by
  unfold Measure.real signalMeasure farSource
  rw [Measure.map_apply p.sender_measurable (far_measurable _ _),
    Measure.restrict_apply ((far_measurable _ _).preimage p.sender_measurable), inter_comm]
  rfl

theorem farSource_mass_le_sourceTracking {σ : ℝ} {p : DeterministicPolicy d} {S : Set (Signal d)}
    (hS : MeasurableSet S) {c : Signal d} {r : ℝ}
    (hball : ∀ᵐ x ∂(sourceLaw d σ).restrict S, p.sender x ∈ closedBall c r)
    {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (ballConstant d * Real.exp (-(r + 1) ^ 2 / 2) * a ^ 2 *
      (sourceLaw d σ).real (farSource σ p S a)) ≤ sourceTracking σ p S := by
  rw [farSource_mass_eq, sourceTracking_eq σ p hS]
  exact far_mass_le_trackingRisk _ _ (signalMeasure_ae_mem_closedBall hball) ha

theorem sourceTracking_mono (σ : ℝ) (p : DeterministicPolicy d) {S T : Set (Signal d)}
    (hST : S ⊆ T) : sourceTracking σ p S ≤ sourceTracking σ p T :=
  lintegral_mono_set (fun _ hx => hST hx)

theorem sourceTracking_biUnion {ι : Type*} (σ : ℝ) (p : DeterministicPolicy d)
    (I : Finset ι) (S : ι → Set (Signal d)) (hS : ∀ i ∈ I, MeasurableSet (S i))
    (hd : (↑I : Set ι).PairwiseDisjoint S) :
    sourceTracking σ p (⋃ i ∈ I, S i) = ∑ i ∈ I, sourceTracking σ p (S i) := by
  let pre (s : Set (Signal d)) : Set (Transcript d) := {q | q.1.1 ∈ s}
  have he : pre (⋃ i ∈ I, S i) = ⋃ i ∈ I, pre (S i) := by
    ext q
    simp [pre]
  unfold sourceTracking
  change (∫⁻ q in pre (⋃ i ∈ I, S i), _ ∂_) = _
  rw [he]
  exact lintegral_biUnion_finset
    (fun i hi j hj hij => (hd hi hj hij).preimage (fun q : Transcript d => q.1.1))
    (fun i hi => (hS i hi).preimage (measurable_fst.comp measurable_fst)) _

/-- The variances of disjoint source components are already weighted by
their source probabilities and share one tracking budget. -/
theorem sum_scatter_le_sourceTracking {ι : Type*} (σ : ℝ) (p : DeterministicPolicy d)
    (I : Finset ι) (S : ι → Set (Signal d)) (c : ι → Signal d) (r : ℝ)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hd : (↑I : Set ι).PairwiseDisjoint S)
    (hball : ∀ i ∈ I, ∀ᵐ x ∂(sourceLaw d σ).restrict (S i), p.sender x ∈ closedBall (c i) r) :
    ENNReal.ofReal (ballConstant d * Real.exp (-(r + 1) ^ 2 / 2) *
      ∑ i ∈ I, scatter (signalMeasure σ p (S i))) ≤ sourceTracking σ p (⋃ i ∈ I, S i) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg, sourceTracking_biUnion σ p I S hS hd]
  · exact Finset.sum_le_sum fun i hi => scatter_le_sourceTracking (hS i hi) (hball i hi)
  · exact fun i _ => mul_nonneg (mul_nonneg (ballConstant_pos d).le (Real.exp_pos _).le)
      (scatter_nonneg (signalMeasure σ p (S i)))

/-- Every retained sender action lies within the trimming threshold. -/
theorem retained_dist_le {σ : ℝ} {p : DeterministicPolicy d} {S : Set (Signal d)} {a : ℝ}
    {x : Signal d} (hx : x ∈ S \ farSource σ p S a) :
    ‖p.sender x - mean (signalMeasure σ p S)‖ ≤ a := by
  exact le_of_not_gt fun h => hx.2 ⟨hx.1, h⟩

end

end Journal.Concentration
