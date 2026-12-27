import Network.FormatSaturationDAG
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecificLimits.Basic

namespace Network

open Set MeasureTheory MeasureTheory.Measure Metric TopologicalSpace
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Lusin's compact restriction on a positive-measure set. Approximate
the preimages of a countable basis and their complements from inside
a positive compact set, with summable discarded mass. -/
theorem saturation_lusin {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [InnerRegularCompactLTTop μ] {E : Set X} {f : X → Y}
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) (hf : Measurable f) :
    ∃ K ⊆ E, IsCompact K ∧ μ K ≠ 0 ∧ ContinuousOn f K := by
  classical
  let x₀ : X := Classical.choice inferInstance
  have hcover : μ (⋃ n : ℕ, E ∩ closedBall x₀ n) ≠ 0 := by
    rw [iUnion_inter_closedBall_nat]
    exact hpos
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hcover
  have hfin : μ (E ∩ closedBall x₀ n) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right (isCompact_closedBall x₀ _).measure_lt_top.ne
  obtain ⟨K₀,hK₀,hc,hKpos⟩ :=
    (hE.inter measurableSet_closedBall).exists_lt_isCompact_of_ne_top hfin hn
  let I := countableBasis Y
  let : Countable I := (countable_countableBasis Y).to_subtype
  obtain ⟨δ,hδ,hbudget⟩ := ENNReal.exists_pos_sum_of_countable' hKpos.ne' (I × Bool)
  let P (i : I × Bool) : Set X :=
    if i.2 then K₀ ∩ f ⁻¹' i.1.val else K₀ \ f ⁻¹' i.1.val
  have hp (i : I × Bool) : MeasurableSet (P i) := by
    have hU := (isOpen_of_mem_countableBasis i.1.property).measurableSet
    unfold P
    split
    · exact hc.measurableSet.inter (hf hU)
    · exact hc.measurableSet.diff (hf hU)
  have hsub (i : I × Bool) : P i ⊆ K₀ := by
    unfold P
    split
    · exact inter_subset_left
    · exact sdiff_subset
  choose C hCsub hCcomp hCerr using fun i : I × Bool =>
    (hp i).exists_isCompact_sdiff_lt (μ := μ)
      (measure_ne_top_of_subset (μ := μ) (hsub i) (hc.measure_lt_top (μ := μ)).ne)
      (hδ i).ne'
  let K := K₀ ∩ ⋂ i : I, C (i,true) ∪ C (i,false)
  have hKK₀ : K ⊆ K₀ := inter_subset_left
  have hKc : IsCompact K := hc.inter_right
    (isClosed_iInter fun i => ((hCcomp (i,true)).union (hCcomp (i,false))).isClosed)
  have hlose : K₀ \ K ⊆ ⋃ i : I × Bool, P i \ C i := by
    intro x hx
    have hx' : ¬ ∀ i : I, x ∈ C (i,true) ∪ C (i,false) := by
      intro h
      exact hx.2 ⟨hx.1,mem_iInter.mpr h⟩
    push Not at hx'
    obtain ⟨i,hi⟩ := hx'
    by_cases hu : f x ∈ i.val
    · refine mem_iUnion.mpr ⟨(i,true),?_⟩
      exact ⟨by simpa [P] using (show x ∈ K₀ ∩ f ⁻¹' i.val from ⟨hx.1,hu⟩),
        fun h => hi (Or.inl h)⟩
    · refine mem_iUnion.mpr ⟨(i,false),?_⟩
      exact ⟨by simpa [P] using (show x ∈ K₀ \ f ⁻¹' i.val from ⟨hx.1,hu⟩),
        fun h => hi (Or.inr h)⟩
  have hloss : μ (K₀ \ K) < μ K₀ := calc
    μ (K₀ \ K) ≤ μ (⋃ i : I × Bool, P i \ C i) := measure_mono hlose
    _ ≤ ∑' i : I × Bool, μ (P i \ C i) := measure_iUnion_le _
    _ ≤ ∑' i : I × Bool, δ i := tsum_le_tsum (fun i => (hCerr i).le)
    _ < μ K₀ := hbudget
  have hKpos' : μ K ≠ 0 := by
    intro hzero
    have hle : μ K₀ ≤ μ K + μ (K₀ \ K) := by
      calc
        μ K₀ = μ (K ∪ K₀ \ K) := congrArg μ (union_sdiff_cancel hKK₀).symm
        _ ≤ _ := measure_union_le _ _
    rw [hzero,zero_add] at hle
    exact (not_lt_of_ge hle) hloss
  refine ⟨K,hKK₀.trans (hK₀.trans inter_subset_left),hKc,hKpos',?_⟩
  apply (isBasis_countableBasis Y).continuousOn_iff.mpr
  intro U hU
  let i : I := ⟨U,hU⟩
  refine ⟨(C (i,false))ᶜ,(hCcomp (i,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hxK⟩
    refine ⟨fun hn => ?_,hxK⟩
    have h := hCsub (i,false) hn
    have h' : x ∈ K₀ \ f ⁻¹' U := by simpa [P,i] using h
    exact h'.2 hx
  · rintro ⟨hn,hxK⟩
    have h := ((mem_iInter.mp hxK.2) i).resolve_right hn
    have h' : x ∈ K₀ ∩ f ⁻¹' U := by simpa [P,i] using hCsub (i,true) h
    exact ⟨h'.2,hxK⟩

end Network
