import Network.FormatConeCode
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace Network

open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped _root_.Topology ENNReal

/-- A compact full-measure carrier admits a compact Lusin restriction
    with arbitrarily small discarded mass. -/
theorem application_fano_lusin_on_compact {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [InnerRegularCompactLTTop μ]
    {C : Set X} (hC : IsCompact C) (hfull : μ Cᶜ = 0) {F : X → Y} (hF : Measurable F)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K ⊆ C, IsCompact K ∧ K.Nonempty ∧ ContinuousOn F K ∧ μ Kᶜ ≤ ε := by
  classical
  let I := countableBasis Y
  let : Countable I := (countable_countableBasis Y).to_subtype
  let loss := min ε 1
  have hLoss : 0 < loss := lt_min hε zero_lt_one
  obtain ⟨δ,hδ,hbudget⟩ := ENNReal.exists_pos_sum_of_countable' hLoss.ne' (I × Bool)
  let P (i : I × Bool) := if i.2 then C ∩ F ⁻¹' i.1.val else C \ F ⁻¹' i.1.val
  have hP (i : I × Bool) : MeasurableSet (P i) := by
    have hi := hF (isOpen_of_mem_countableBasis i.1.property).measurableSet
    unfold P
    split
    · exact hC.measurableSet.inter hi
    · exact hC.measurableSet.diff hi
  choose Kpart hsub hcomp herr using fun i : I × Bool =>
    (hP i).exists_isCompact_sdiff_lt (μ := μ) (measure_ne_top μ _) (hδ i).ne'
  let K := C ∩ ⋂ i : I, Kpart (i,true) ∪ Kpart (i,false)
  have hKC : K ⊆ C := inter_subset_left
  have hKc : IsCompact K := hC.inter_right
    (isClosed_iInter fun i => ((hcomp (i,true)).union (hcomp (i,false))).isClosed)
  have hcover : C \ K ⊆ ⋃ i : I × Bool, P i \ Kpart i := by
    intro x hx
    have hnot : ¬ ∀ i : I, x ∈ Kpart (i,true) ∪ Kpart (i,false) := fun h =>
      hx.2 ⟨hx.1,mem_iInter.mpr h⟩
    push Not at hnot
    obtain ⟨i,hi⟩ := hnot
    by_cases h : F x ∈ i.val
    · exact mem_iUnion.mpr ⟨(i,true),by simpa [P] using
        (show x ∈ (C ∩ F ⁻¹' i.val) \ Kpart (i,true) from ⟨⟨hx.1,h⟩,fun hn => hi (Or.inl hn)⟩)⟩
    · exact mem_iUnion.mpr ⟨(i,false),by simpa [P] using
        (show x ∈ (C \ F ⁻¹' i.val) \ Kpart (i,false) from ⟨⟨hx.1,h⟩,fun hn => hi (Or.inr hn)⟩)⟩
  have herrK : μ Kᶜ < loss := by
    have he : Kᶜ = Cᶜ ∪ (C \ K) := by
      ext x
      by_cases hx : x ∈ C
      · simp [hx]
      · have hn : x ∉ K := fun h => hx (hKC h)
        simp [hx,hn]
    calc
      μ Kᶜ ≤ μ (C \ K) := by
        rw [he]
        exact (measure_union_le _ _).trans_eq (by rw [hfull,zero_add])
      _ ≤ μ (⋃ i : I × Bool, P i \ Kpart i) := measure_mono hcover
      _ ≤ ∑' i : I × Bool, μ (P i \ Kpart i) := measure_iUnion_le _
      _ ≤ ∑' i : I × Bool, δ i := tsum_le_tsum (fun i => (herr i).le)
      _ < loss := hbudget
  have hKn : K.Nonempty := by
    by_contra! h
    have hlt : μ Kᶜ < 1 := herrK.trans_le (min_le_right _ _)
    simp [h] at hlt
  refine ⟨K,hKC,hKc,hKn,?_,herrK.le.trans (min_le_left _ _)⟩
  apply (isBasis_countableBasis Y).continuousOn_iff.mpr
  intro U hU
  let i : I := ⟨U,hU⟩
  refine ⟨(Kpart (i,false))ᶜ,(hcomp (i,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hxK⟩
    refine ⟨fun hn => ?_,hxK⟩
    have h' : x ∈ C \ F ⁻¹' U := by simpa [P,i] using hsub (i,false) hn
    exact h'.2 hx
  · rintro ⟨hn,hxK⟩
    have h := ((mem_iInter.mp hxK.2) i).resolve_right hn
    have h' : x ∈ C ∩ F ⁻¹' U := by simpa [P,i] using hsub (i,true) h
    exact ⟨h'.2,hxK⟩

/-- The actual independent uniform law is the restriction of ambient
    volume to the full source cube. Its inner regularity gives Lusin
    restrictions with errors tending to zero. -/
theorem application_fano_uniform_lusin (s : ℕ) : FormatLusinRestriction s formatUnitUniform := by
  intro d b F hF ε hε
  let C : Set (Fin s → Block d) := univ.pi fun _ => univ.pi fun _ => Icc (0:ℝ) 1
  let μ := iidSource formatUnitUniform (fun _ : Fin s => d)
  have hμ : μ = volume.restrict C := by
    unfold μ iidSource formatUnitUniform C
    simp_rw [← Measure.restrict_pi_pi, ← volume_pi]
  have hreg : InnerRegularCompactLTTop μ := by rw [hμ]; infer_instance
  have hfull : μ Cᶜ = 0 := by
    have hae := ae_supported_iid (d := fun _ : Fin s => d) measurableSet_Icc formatUnitUniform_supported
    apply mem_ae_iff.mp
    filter_upwards [hae] with x hx
    exact fun i _ k _ => hx i k
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K,hKC,hK,hKn,hcont,herr⟩ := application_fano_lusin_on_compact hC hfull hF (ENNReal.ofReal_pos.mpr hε)
  exact ⟨K,hK,hKn,hcont,fun x hx i k => hKC hx i (mem_univ _) k (mem_univ _),herr⟩

theorem application_fano_cone_RMS (q : ℕ) :
    closure (FormatConeRMSLimits (fanoIndex q) formatUnitUniform) = Ici ((3:ℝ)^q) :=
  format_fano_uniform_cone_RMS q (application_fano_uniform_lusin _)

#print axioms Network.application_fano_uniform_lusin
#print axioms Network.application_fano_cone_RMS

end Network
