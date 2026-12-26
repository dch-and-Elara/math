import SourceBins.Grid
import Comparison.Cross

namespace Journal.SourceBins

open Journal.Gaussian Journal.Comparison MeasureTheory Set
open scoped BigOperators Function

variable {d : ℕ}

/-- The selection test uses the full source probability of each bin. -/
noncomputable def keptIndices (ν : Measure (Signal d)) (e : Signal d) (L w threshold : ℝ) :
    Finset (BinIndex L w) := by
  classical
  exact Finset.univ.filter (fun i => threshold ≤ ν.real (sourceBin e L w i))

theorem mem_keptIndices {ν : Measure (Signal d)} {e : Signal d} {L w threshold : ℝ} {i : BinIndex L w} :
    i ∈ keptIndices ν e L w threshold ↔ threshold ≤ ν.real (sourceBin e L w i) := by
  classical
  simp [keptIndices]

theorem keptIndices_mass_pos {ν : Measure (Signal d)} {e : Signal d} {L w threshold : ℝ}
    {i : BinIndex L w} (ht : 0 < threshold) (hi : i ∈ keptIndices ν e L w threshold) :
    0 < ν.real (sourceBin e L w i) := ht.trans_le (mem_keptIndices.mp hi)

noncomputable def keptSource (ν : Measure (Signal d)) (e : Signal d) (L w threshold : ℝ) : Set (Signal d) :=
  ⋃ i ∈ keptIndices ν e L w threshold, sourceBin e L w i

theorem measurableSet_keptSource (ν : Measure (Signal d)) (e : Signal d) (L w threshold : ℝ) :
    MeasurableSet (keptSource ν e L w threshold) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurableSet_sourceBin e L w i

theorem keptSource_subset_band (ν : Measure (Signal d)) (e : Signal d) (L w threshold : ℝ) :
    keptSource ν e L w threshold ⊆ projectionBand e L :=
  iUnion_subset fun i => iUnion_subset fun _ => sourceBin_subset_band e L w i

/-- The omitted part of the band is covered by the discarded low-mass bins. -/
theorem source_loss_le (ν : Measure (Signal d)) [IsFiniteMeasure ν] (e : Signal d)
    (L : ℝ) {w threshold : ℝ} (hw : 0 < w) (ht : 0 ≤ threshold) :
    ν.real (projectionBand e L \ keptSource ν e L w threshold) ≤ (binCount L w : ℝ) * threshold := by
  classical
  let F : Finset (BinIndex L w) := Finset.univ.filter (fun i => ν.real (sourceBin e L w i) < threshold)
  have hsub : projectionBand e L \ keptSource ν e L w threshold ⊆ ⋃ i ∈ F, sourceBin e L w i := by
    intro x hx
    have hband : x ∈ ⋃ i : BinIndex L w, sourceBin e L w i := by
      rw [iUnion_sourceBin e L hw]
      exact hx.1
    obtain ⟨i,hi⟩ := mem_iUnion.mp hband
    have hlow : ν.real (sourceBin e L w i) < threshold := by
      apply lt_of_not_ge
      intro hmass
      exact hx.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨mem_keptIndices.mpr hmass,hi⟩⟩)
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlow⟩,hi⟩⟩
  have hcard : F.card ≤ binCount L w := (Finset.card_le_univ F).trans_eq (Fintype.card_fin _)
  calc
    _ ≤ ν.real (⋃ i ∈ F, sourceBin e L w i) := measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ∑ i ∈ F, ν.real (sourceBin e L w i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ F, threshold := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ = (F.card : ℝ) * threshold := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ht

section Pullback

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Discarding bins loses at most the full-source bound within any event
of a space carrying that source marginal. -/
theorem event_loss_le_of_map (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure (Signal d))
    [IsFiniteMeasure ν] {X : Ω → Signal d} (hX : Measurable X) (hmap : μ.map X = ν)
    (e : Signal d) (L : ℝ) {w threshold : ℝ} (hw : 0 < w) (ht : 0 ≤ threshold) (A : Set Ω) :
    μ.real ((A ∩ X ⁻¹' projectionBand e L) \ (A ∩ X ⁻¹' keptSource ν e L w threshold)) ≤
      (binCount L w : ℝ) * threshold := by
  let U := projectionBand e L \ keptSource ν e L w threshold
  have hU : MeasurableSet U := (measurableSet_projectionBand e L).diff (measurableSet_keptSource ν e L w threshold)
  have hsub : (A ∩ X ⁻¹' projectionBand e L) \ (A ∩ X ⁻¹' keptSource ν e L w threshold) ⊆ X ⁻¹' U := by
    intro q hq
    exact ⟨hq.1.2, fun hk => hq.2 ⟨hq.1.1,hk⟩⟩
  calc
    _ ≤ μ.real (X ⁻¹' U) := measureReal_mono hsub
    _ = ν.real U := by unfold Measure.real; rw [← Measure.map_apply hX hU, hmap]
    _ ≤ _ := source_loss_le ν e L hw ht

end Pullback

theorem measurableSet_sender_trim (σ : ℝ) (e : Signal d) (L w threshold : ℝ)
    {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    MeasurableSet (A ∩ Prod.fst ⁻¹' keptSource (sourceLaw d σ) e L w threshold) :=
  hA.inter ((measurableSet_keptSource (sourceLaw d σ) e L w threshold).preimage measurable_fst)

theorem sender_event_loss_le (σ : ℝ) (p : NonSignalingPolicy d) (e : Signal d) (L : ℝ)
    {w threshold : ℝ} (hw : 0 < w) (ht : 0 ≤ threshold) (A : Set (SenderMark d)) :
    (senderLaw σ p).real ((A ∩ Prod.fst ⁻¹' projectionBand e L) \
      (A ∩ Prod.fst ⁻¹' keptSource (sourceLaw d σ) e L w threshold)) ≤ (binCount L w : ℝ) * threshold :=
  event_loss_le_of_map (senderLaw σ p) (sourceLaw d σ) measurable_fst (senderLaw_map_source σ p) e L hw ht A

/-- The sender mass admitted by the kept bins is the sum of the actual
sender-event masses in those bins. -/
theorem sender_kept_mass_eq_sum (σ : ℝ) (p : NonSignalingPolicy d) (e : Signal d) (L : ℝ)
    {w : ℝ} (hw : 0 < w) (threshold : ℝ) {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    (senderLaw σ p).real (A ∩ Prod.fst ⁻¹' keptSource (sourceLaw d σ) e L w threshold) =
      ∑ i ∈ keptIndices (sourceLaw d σ) e L w threshold,
        (senderLaw σ p).real (A ∩ Prod.fst ⁻¹' sourceBin e L w i) := by
  let F := keptIndices (sourceLaw d σ) e L w threshold
  have he : A ∩ Prod.fst ⁻¹' keptSource (sourceLaw d σ) e L w threshold =
      ⋃ i ∈ F, (A ∩ Prod.fst ⁻¹' sourceBin e L w i) := by
    ext m
    simp only [F, keptSource, mem_inter_iff, mem_preimage, mem_iUnion]
    exact ⟨fun ⟨hm, i, hi, hx⟩ => ⟨i, hi, hm, hx⟩, fun ⟨i, hi, hm, hx⟩ => ⟨hm, i, hi, hx⟩⟩
  rw [he]
  apply measureReal_biUnion_finset
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun m hi hj =>
      Set.disjoint_left.mp (sourceBin_pairwiseDisjoint e L hw hij) hi.2 hj.2
  · exact fun i _ => hA.inter ((measurableSet_sourceBin e L w i).preimage measurable_fst)
  · exact fun i _ => measure_ne_top _ _

/-- The lost mass bound also applies after lifting a sender event to the
original actual transcript. -/
theorem actual_sender_event_loss_le (σ : ℝ) (p : NonSignalingPolicy d) (e : Signal d) (L : ℝ)
    {w threshold : ℝ} (hw : 0 < w) (ht : 0 ≤ threshold) {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    (actualLaw σ p).real (senderMark ⁻¹' ((A ∩ Prod.fst ⁻¹' projectionBand e L) \
      (A ∩ Prod.fst ⁻¹' keptSource (sourceLaw d σ) e L w threshold))) ≤ (binCount L w : ℝ) * threshold := by
  have hE := (hA.inter ((measurableSet_projectionBand e L).preimage measurable_fst)).diff
    (measurableSet_sender_trim σ e L w threshold hA)
  unfold Measure.real
  rw [← Measure.map_apply measurable_senderMark hE, ← law_actual σ p,
    law_map_senderMark σ p measurable_snd]
  exact sender_event_loss_le σ p e L hw ht A

#print axioms source_loss_le
#print axioms sender_event_loss_le
#print axioms sender_kept_mass_eq_sum
#print axioms actual_sender_event_loss_le

end Journal.SourceBins
