import Network.FormatMetadata
import Network.FormatDefinability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace Network

open Set MeasureTheory

variable {A I : Type} {s d r b : ℕ} {S : SideInfo s}

structure FormatSymbolAtlas (A I : Type*) where
  tag : A → I
  rank : I → ℕ
  pack : (j : I) → A → Block (rank j)
  unpack : (j : I) → Block (rank j) → A
  inverse : ∀ x, unpack (tag x) (pack (tag x) x) = x

private abbrev FormatSlots (atlas : FormatSymbolAtlas A I) (mask : Fin d → I) :=
  Σ k : Fin d, Fin (atlas.rank (mask k))

private noncomputable def formatSlotEmbedding (atlas : FormatSymbolAtlas A I)
    (mask : Fin d → I) (h : ∑ k, atlas.rank (mask k) ≤ r) : FormatSlots atlas mask ↪ Fin r :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [FormatSlots, Fintype.card_sigma] using h))

private noncomputable def formatAtlasPackOn (atlas : FormatSymbolAtlas A I)
    (mask : Fin d → I) (h : ∑ k, atlas.rank (mask k) ≤ r) (x : Fin d → A) (i : Fin r) : ℝ := by
  classical
  let e := formatSlotEmbedding atlas mask h
  exact if he : ∃ j, e j = i then
    atlas.pack (mask he.choose.1) (x he.choose.1) he.choose.2 else 0

private theorem formatAtlasPackOn_slot (atlas : FormatSymbolAtlas A I)
    (mask : Fin d → I) (h : ∑ k, atlas.rank (mask k) ≤ r) (x : Fin d → A)
    (j : FormatSlots atlas mask) :
    formatAtlasPackOn atlas mask h x (formatSlotEmbedding atlas mask h j) =
      atlas.pack (mask j.1) (x j.1) j.2 := by
  classical
  unfold formatAtlasPackOn
  have he : ∃ l, formatSlotEmbedding atlas mask h l = formatSlotEmbedding atlas mask h j := ⟨j,rfl⟩
  rw [dite_eq_left he, (formatSlotEmbedding atlas mask h).injective he.choose_spec]

noncomputable def formatAtlasMaskCharts (atlas : FormatSymbolAtlas A I)
    (mask : Fin s → Fin d → I) (r : ℕ) : FormatMaskCharts A s d r where
  pack i x := if h : ∑ k, atlas.rank (mask i k) ≤ r then formatAtlasPackOn atlas (mask i) h x else 0
  unpack i v k := if h : ∑ j, atlas.rank (mask i j) ≤ r then
      atlas.unpack (mask i k) (fun l => v (formatSlotEmbedding atlas (mask i) h ⟨k,l⟩))
    else atlas.unpack (mask i k) 0

/-- For a fixed mask all coordinate lookups and padding positions are
    fixed. The chart maps compose inside the same definable language. -/
theorem format_atlas_mask_definable (D : FormatDefinability)
    (hconst : ∀ {X Y : Type} (y : Y), D.Map (fun _ : X => y))
    (atlas : FormatSymbolAtlas A I) (hp : ∀ j, D.Map (atlas.pack j))
    (hu : ∀ j, D.Map (atlas.unpack j)) (mask : Fin s → Fin d → I) (r : ℕ) (i : Fin s) :
    D.Map ((formatAtlasMaskCharts atlas mask r).pack i) ∧
      D.Map ((formatAtlasMaskCharts atlas mask r).unpack i) := by
  classical
  by_cases h : ∑ k, atlas.rank (mask i k) ≤ r
  · constructor
    · simp only [formatAtlasMaskCharts, dite_eq_left h]
      apply D.tuple
      intro l
      by_cases he : ∃ j, formatSlotEmbedding atlas (mask i) h j = l
      · simp only [formatAtlasPackOn, dite_eq_left he]
        exact D.comp (D.comp (D.eval _) (hp _)) (D.eval _)
      · simp only [formatAtlasPackOn, dite_eq_right he]
        exact hconst 0
    · simp only [formatAtlasMaskCharts, dite_eq_left h]
      apply D.tuple
      intro k
      exact D.comp (D.tuple fun l => D.eval (formatSlotEmbedding atlas (mask i) h ⟨k,l⟩)) (hu _)
  · constructor
    · simp only [formatAtlasMaskCharts, dite_eq_right h]
      exact hconst 0
    · simp only [formatAtlasMaskCharts, dite_eq_right h]
      exact hconst _

#print axioms Network.format_atlas_mask_definable

theorem format_atlas_pack_exact (atlas : FormatSymbolAtlas A I)
    (x : Fin s → Fin d → A) (h : ∀ i, ∑ k, atlas.rank (atlas.tag (x i k)) ≤ r) (i : Fin s) :
    let c := formatAtlasMaskCharts atlas (fun j k => atlas.tag (x j k)) r
    c.unpack i (c.pack i (x i)) = x i := by
  intro c
  funext k
  dsimp only [c, formatAtlasMaskCharts]
  rw [dite_eq_left (h i), dite_eq_left (h i)]
  have he : (fun l => formatAtlasPackOn atlas (fun j => atlas.tag (x i j)) (h i) (x i)
    (formatSlotEmbedding atlas (fun j => atlas.tag (x i j)) (h i) ⟨k,l⟩)) =
      atlas.pack (atlas.tag (x i k)) (x i k) := by
    funext l
    exact formatAtlasPackOn_slot atlas _ (h i) (x i) ⟨k,l⟩
  rw [he, atlas.inverse]

theorem format_atlas_index_exact [Encodable I] [Nonempty I]
    (atlas : FormatSymbolAtlas A I) (lin : GraphLinearIndexCode S r b) (hlin : GraphLinearExact lin) :
    let f := formatMetadataCode (fun (x : Fin s → Fin d → A) i k => atlas.tag (x i k))
      (fun m => formatAtlasMaskCharts atlas m r) lin
    ∀ x, (∀ i, ∑ k, atlas.rank (atlas.tag (x i k)) ≤ r) →
      ∀ i, f.decode i (f.send x, fun j => x j) = x i := by
  intro f x hx i
  exact (format_metadata_execution _ _ lin hlin x i).trans (format_atlas_pack_exact atlas x hx i)

section Measurable

variable [MeasurableSpace A] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem formatAtlasMaskCharts_measurable (atlas : FormatSymbolAtlas A I)
    (hp : ∀ j, Measurable (atlas.pack j)) (mask : Fin s → Fin d → I) (i : Fin s) :
    Measurable ((formatAtlasMaskCharts atlas mask r).pack i) := by
  classical
  by_cases h : ∑ k, atlas.rank (mask i k) ≤ r
  · simp only [formatAtlasMaskCharts, dite_eq_left h]
    apply Measurable.of_eval
    intro j
    dsimp only [formatAtlasPackOn]
    split_ifs with hj
    · exact (measurable_pi_apply _).comp ((hp _).comp (measurable_pi_apply _))
    · exact measurable_const
  · simp only [formatAtlasMaskCharts, dite_eq_right h]
    exact measurable_const

theorem format_atlas_index_measurable [Encodable I] [Nonempty I]
    (atlas : FormatSymbolAtlas A I) (ht : Measurable atlas.tag) (hp : ∀ j, Measurable (atlas.pack j))
    (lin : GraphLinearIndexCode S r b) :
    Measurable (formatMetadataCode (fun (x : Fin s → Fin d → A) i k => atlas.tag (x i k))
      (fun m => formatAtlasMaskCharts atlas m r) lin).send := by
  classical
  let tag (x : Fin s → Fin d → A) (i : Fin s) (k : Fin d) := atlas.tag (x i k)
  let g (m : Fin s → Fin d → I) (x : Fin s → Fin d → A) : Block b :=
    lin.send (fun i => (formatAtlasMaskCharts atlas m r).pack i (x i))
  have htag : Measurable tag := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    ht.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hg (m : Fin s → Fin d → I) : Measurable (g m) :=
    lin.send.continuous_of_finiteDimensional.measurable.comp (Measurable.of_eval fun i =>
      (formatAtlasMaskCharts_measurable atlas hp m i).comp (measurable_pi_apply i))
  have hsel : Measurable (fun x => g (tag x) x) := by
    intro U hU
    have he : (fun x => g (tag x) x) ⁻¹' U = ⋃ m, tag ⁻¹' {m} ∩ (g m) ⁻¹' U := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hx => ⟨_,rfl,hx⟩, fun ⟨m,he,hm⟩ => he.symm ▸ hm⟩
    rw [he]
    exact MeasurableSet.iUnion fun m => (htag (measurableSet_singleton m)).inter (hg m hU)
  apply Measurable.of_eval
  intro k
  refine Fin.addCases ?_ (fun j => ?_) k
  · intro i
    simpa only [formatMetadataCode, Fin.addCases_left, tag, Function.comp_def] using
      (measurable_of_countable (fun m => (Encodable.encode m:ℝ))).comp htag
  · simpa only [formatMetadataCode, Fin.addCases_right, g, tag, Function.comp_def] using
      (measurable_pi_apply j).comp hsel

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem format_atlas_ae_exact [Encodable I] [Nonempty I]
    (atlas : FormatSymbolAtlas A I) (μ : Measure A) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : ∀ᵐ x ∂μ, atlas.rank (atlas.tag x) ≤ m)
    (lin : GraphLinearIndexCode S (m*d) b) (hlin : GraphLinearExact lin) :
    let f := formatMetadataCode (fun (x : Fin s → Fin d → A) i k => atlas.tag (x i k))
      (fun t => formatAtlasMaskCharts atlas t (m*d)) lin
    ∀ᵐ x ∂Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ)),
      ∀ i, f.decode i (f.send x, fun j => x j) = x i := by
  intro f
  let ν := Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ))
  have hB (i : Fin s) (k : Fin d) : ∀ᵐ x ∂ν, atlas.rank (atlas.tag (x i k)) ≤ m :=
    (((measurePreserving_eval (fun _ : Fin d => μ) k).comp
      (measurePreserving_eval (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ)) i)).quasiMeasurePreserving.ae hm)
  have hAll : ∀ᵐ x ∂ν, ∀ i k, atlas.rank (atlas.tag (x i k)) ≤ m :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hB i)
  apply hAll.mono
  intro x hx i
  apply format_atlas_index_exact atlas lin hlin x _ i
  intro j
  calc
    _ ≤ ∑ _ : Fin d, m := Finset.sum_le_sum fun k _ => hx j k
    _ = _ := by simp [mul_comm]

end Measurable

#print axioms Network.format_atlas_index_exact
#print axioms Network.format_atlas_index_measurable
#print axioms Network.format_atlas_ae_exact

end Network
