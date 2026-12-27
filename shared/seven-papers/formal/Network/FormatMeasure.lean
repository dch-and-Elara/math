import Mathlib.MeasureTheory.Constructions.Pi

namespace Network

open Set MeasureTheory Filter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A dominated submeasure supported on a relation either charges the exceptional
    first-factor cylinder or its second marginal charges one ordinary fiber.
    The restricted law need not be independent. -/
theorem format_submeasure_fiber (μ : Measure X) (η : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (ν : Measure (X × Y)) (hν : ν ≤ μ.prod η)
    {S : Set (X × Y)} (hS : MeasurableSet S) (hpos : ν S ≠ 0)
    {E : Set X} (hE : MeasurableSet E) :
    ν (Prod.fst ⁻¹' E) ≠ 0 ∨
      ∃ x ∉ E, (ν.restrict S).map Prod.snd (Prod.mk x ⁻¹' S) ≠ 0 := by
  classical
  by_contra! h
  let νS := ν.restrict S
  let κ := νS.map Prod.snd
  have hκ : κ ≤ η := by
    calc
      κ ≤ (μ.prod η).map Prod.snd :=
        Measure.map_mono ((Measure.restrict_le_self (s := S)).trans hν) measurable_snd
      _ = η := by simp
  have : IsFiniteMeasure κ := isFiniteMeasure_of_le η hκ
  let T := S \ (Prod.fst ⁻¹' E)
  have hT : MeasurableSet T := hS.diff (measurable_fst hE)
  have hzero (x : X) : κ (Prod.mk x ⁻¹' T) = 0 := by
    by_cases hx : x ∈ E
    · have he : Prod.mk x ⁻¹' T = ∅ := by ext y; simp [T, hx]
      simp [he]
    · have he : Prod.mk x ⁻¹' T = Prod.mk x ⁻¹' S := by ext y; simp [T, hx]
      rw [he]
      exact h.2 x hx
  have hμκ : μ.prod κ T = 0 :=
    (Measure.measure_prod_null hT).2 (Eventually.of_forall hzero)
  have hκμ : κ.prod μ (Prod.swap ⁻¹' T) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurable_swap hT)]
    simpa [preimage_preimage, Function.comp_def] using hμκ
  let N : Set Y := {y | μ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' T)) = 0}
  have hN : MeasurableSet N :=
    (measurable_measure_prodMk_left (ν := μ) (measurable_swap hT))
      (measurableSet_singleton 0)
  have ha : ∀ᵐ y ∂κ, y ∈ N := (Measure.measure_prod_null (measurable_swap hT)).1 hκμ
  have hpart₁ : νS (Prod.snd ⁻¹' Nᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd hN.compl]
    exact ae_iff.mp ha
  have hpart₂ : νS (T ∩ (Prod.snd ⁻¹' N)) = 0 := by
    have hm : MeasurableSet (T ∩ (Prod.snd ⁻¹' N)) := hT.inter (measurable_snd hN)
    apply nonpos_iff_eq_zero.mp
    apply ((Measure.restrict_le_self (s := S)).trans hν) _
      |>.trans
    rw [← Measure.measurePreserving_swap.measure_preimage hm.nullMeasurableSet]
    apply le_of_eq
    apply (Measure.measure_prod_null (measurable_swap hm)).2
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ N
    · change μ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' T)) = 0 at hy
      have hsubset : Prod.mk y ⁻¹' (Prod.swap ⁻¹' (T ∩ (Prod.snd ⁻¹' N))) ⊆
          Prod.mk y ⁻¹' (Prod.swap ⁻¹' T) :=
        preimage_mono (preimage_mono inter_subset_left)
      exact measure_mono_null hsubset hy
    · have he : Prod.mk y ⁻¹' (Prod.swap ⁻¹' (T ∩ (Prod.snd ⁻¹' N))) = ∅ := by
        ext x
        simp [hy]
      change μ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' (T ∩ (Prod.snd ⁻¹' N)))) = 0
      rw [he, measure_empty]
  have hcover : T ⊆ (T ∩ (Prod.snd ⁻¹' N)) ∪ (Prod.snd ⁻¹' Nᶜ) := by
    intro z hz
    by_cases hzN : z.2 ∈ N
    · exact Or.inl ⟨hz, hzN⟩
    · exact Or.inr hzN
  have hTzero : νS T = 0 := measure_mono_null hcover (measure_union_null hpart₂ hpart₁)
  rw [Measure.restrict_apply hT, inter_eq_left.mpr sdiff_subset] at hTzero
  apply hpos
  exact measure_mono_null (subset_sdiff_union S (Prod.fst ⁻¹' E))
    (measure_union_null hTzero h.1)

/-- Product essential fullness at a binary split. Outside the exceptional set
    each fiber has complement of positive mass. -/
theorem format_product_not_concentrated (μ : Measure X) (η : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {S : Set (X × Y)} (hS : MeasurableSet S) {E : Set X}
    (hE : μ Eᶜ ≠ 0) (hF : ∀ x ∉ E, η (Prod.mk x ⁻¹' S)ᶜ ≠ 0) :
    μ.prod η Sᶜ ≠ 0 := by
  intro h
  have hae := (Measure.measure_prod_null hS.compl).mp h
  apply hE
  apply ae_iff.mp
  filter_upwards [hae] with x hx
  by_contra hxe
  exact hF x hxe hx

#print axioms Network.format_submeasure_fiber
#print axioms Network.format_product_not_concentrated

end Network
