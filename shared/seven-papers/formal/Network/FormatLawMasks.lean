import Network.FormatLawAtlas
import Network.FormatMaskLower
import Network.FormatMetadataPieces

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped _root_.Topology ENNReal

variable {s d b m : ℕ} {S : SideInfo s}

abbrev FormatMask (I : Type) (s d : ℕ) := Fin s → Fin d → I

noncomputable def formatMaskSlots {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : Fin d → I) : (Σ j : Fin d, Fin (atlas.rank (mask j))) ≃ Fin (∑ j, atlas.rank (mask j)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

noncomputable def formatMaskPack {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : Fin d → I) (x : Fin d → Block m) : Block (∑ j, atlas.rank (mask j)) := fun k =>
  let j := (formatMaskSlots atlas mask).symm k
  atlas.pack (mask j.1) (x j.1) j.2

noncomputable def formatMaskUnpack {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : Fin d → I) (x : Block (∑ j, atlas.rank (mask j))) (j : Fin d) : Block m :=
  atlas.unpack (mask j) (fun l => x (formatMaskSlots atlas mask ⟨j,l⟩))

theorem format_mask_inverse {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : Fin d → I) (x : Fin d → Block m) (h : ∀ j, atlas.tag (x j) = mask j) :
    formatMaskUnpack atlas mask (formatMaskPack atlas mask x) = x := by
  funext j
  have he : (fun l => formatMaskPack atlas mask x (formatMaskSlots atlas mask ⟨j,l⟩)) =
      atlas.pack (mask j) (x j) := by funext l; unfold formatMaskPack; rw [Equiv.symm_apply_apply]
  change atlas.unpack (mask j) _ = x j
  rw [he,← h j]
  exact atlas.inverse _

theorem format_mask_pack_measurable {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (hp : ∀ j, Measurable (atlas.pack j)) (mask : Fin d → I) : Measurable (formatMaskPack atlas mask) := by
  apply Measurable.of_eval
  intro k
  let j := (formatMaskSlots atlas mask).symm k
  exact (measurable_pi_apply j.2).comp ((hp _).comp (measurable_pi_apply j.1))

theorem format_mask_pack_definable {I : Type} (D : FormatDefinability)
    (atlas : FormatSymbolAtlas (Block m) I) (hp : ∀ j, D.Map (atlas.pack j)) (mask : Fin d → I) :
    D.Map (formatMaskPack atlas mask) := by
  apply D.tuple
  intro k
  let j := (formatMaskSlots atlas mask).symm k
  exact D.comp (D.comp (D.eval j.1) (hp _)) (D.eval j.2)

theorem format_mask_unpack_definable {I : Type} (D : FormatDefinability)
    (atlas : FormatSymbolAtlas (Block m) I) (hu : ∀ j, D.Map (atlas.unpack j)) (mask : Fin d → I) :
    D.Map (formatMaskUnpack atlas mask) := by
  apply D.tuple
  intro j
  exact D.comp (D.tuple fun l => D.eval (formatMaskSlots atlas mask ⟨j,l⟩)) (hu _)

abbrev formatMaskWidth {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : FormatMask I s d) (i : Fin s) := ∑ j, atlas.rank (mask i j)

abbrev formatMaskRank {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : FormatMask I s d) (l : Fin (s*d)) :=
  let ij := finProdFinEquiv.symm l
  atlas.rank (mask ij.1 ij.2)

private noncomputable def formatMaskSplit {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : FormatMask I s d) :=
  MeasurableEquiv.piCongrLeft
    (fun ij : Fin s × Fin d => Block (atlas.rank (mask ij.1 ij.2))) finProdFinEquiv.symm

/-- Indexing individual intrinsic coordinates by group and position is
    equivalent to one finite family of chart variables. -/
noncomputable def formatMaskGather {I : Type} (atlas : FormatSymbolAtlas (Block m) I) (mask : FormatMask I s d)
    (x : Source (formatMaskRank atlas mask)) : Source (formatMaskWidth atlas mask) :=
  fun i k => let j := (formatMaskSlots atlas (mask i)).symm k
    formatMaskSplit atlas mask x (i,j.1) j.2
theorem format_mask_gather_measurable {I : Type} (atlas : FormatSymbolAtlas (Block m) I)
    (mask : FormatMask I s d) : Measurable (formatMaskGather atlas mask) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  let j := (formatMaskSlots atlas (mask i)).symm k
  exact (measurable_pi_apply j.2).comp
    ((measurable_pi_apply (i,j.1)).comp (formatMaskSplit atlas mask).measurable)
noncomputable def format_mask_conditional_law {I : Type} [MeasurableSpace I]
    (atlas : FormatSymbolAtlas (Block m) I) (μ : Measure (Block m)) (mask : FormatMask I s d) :
    (l : Fin (s*d)) → Measure (Block (formatMaskRank atlas mask l)) := fun l =>
  let ij := finProdFinEquiv.symm l
  ((μ[|atlas.tag ⁻¹' {mask ij.1 ij.2}]).map (atlas.pack (mask ij.1 ij.2)))

private theorem format_pi_conditioned {s : ℕ} {X : Fin s → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin s) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ∀ i, Set (X i)) (hm : ∀ i, MeasurableSet (C i)) (hp : ∀ i, μ i (C i) ≠ 0) :
    (Measure.pi μ)[|univ.pi C] = Measure.pi (fun i => (μ i)[|C i]) := by
  rw [format_conditional_product μ C hm hp, ProbabilityTheory.cond, Measure.pi_pi]
  rw [ENNReal.prod_inv_distrib]
  exact fun i _ _ _ _ => Or.inl (hp i)

private theorem format_pi_currying {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ι → κ → Type} [∀ i j, MeasurableSpace (X i j)]
    (μ : ∀ i j, Measure (X i j)) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi (fun ij : ι × κ => μ ij.1 ij.2)).map (fun z i j => z (i,j)) =
      Measure.pi (fun i => Measure.pi (μ i)) := by
  classical
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun i => Set.pi univ '' Set.pi univ fun j => {U : Set (X i j) | MeasurableSet U})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun i => ⟨fun _ => univ, fun _ => ⟨fun _ => univ, by simp, by simp⟩,
      fun _ => measure_lt_top _ _, iUnion_const _⟩) ?_
  intro Q hQ
  choose U hU hQU using hQ
  have hUM (i : ι) (j : κ) : MeasurableSet (U i j) := hU i j (mem_univ _)
  have hM : Measurable (fun (z : (ij : ι × κ) → X ij.1 ij.2) i j => z (i,j)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i,j)
  rw [Measure.map_apply hM (.univ_pi fun i => (hQU i) ▸ .univ_pi (hUM i))]
  have hQeq : Q = fun i => univ.pi (U i) := funext fun i => (hQU i).symm
  rw [hQeq]
  rw [show (fun (z : (ij : ι × κ) → X ij.1 ij.2) i j => z (i,j)) ⁻¹'
      univ.pi (fun i => univ.pi (U i)) = univ.pi (fun ij : ι × κ => U ij.1 ij.2) by
    ext x; simp [Set.mem_pi, Prod.forall]]
  simp_rw [Measure.pi_pi]
  exact Fintype.prod_prod_type _
/-- The pushforward of the actual block law conditioned on the complete
    mask equals the independent chart-coordinate law. -/
theorem format_mask_pushforward {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    (atlas : FormatSymbolAtlas (Block m) I) (μ : Measure (Block m)) [IsProbabilityMeasure μ]
    (htag : Measurable atlas.tag) (hp : ∀ j, Measurable (atlas.pack j)) (mask : FormatMask I s d)
    (hpos : ∀ i j, μ (atlas.tag ⁻¹' {mask i j}) ≠ 0) :
    let ν := Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ))
    let E : Set (Fin s → Fin d → Block m) := {x | ∀ i j, atlas.tag (x i j) = mask i j}
    (ν[|E]).map (fun x i => formatMaskPack atlas (mask i) (x i)) =
      (Measure.pi (format_mask_conditional_law atlas μ mask)).map (formatMaskGather atlas mask) := by
  intro ν E
  let C (i : Fin s) (j : Fin d) := atlas.tag ⁻¹' {mask i j}
  let W : Fin s → Set (Fin d → Block m) := fun i => univ.pi (C i)
  let μd := Measure.pi (fun _ : Fin d => μ)
  have hm (i : Fin s) (j : Fin d) : MeasurableSet (C i j) := htag (measurableSet_singleton _)
  have hW (i : Fin s) : μd (W i) ≠ 0 := by rw [Measure.pi_pi]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hpos i j
  have he : E = univ.pi W := by ext x; simp [E,W,C,Set.mem_pi]
  rw [he,format_pi_conditioned (fun _ : Fin s => μd) W (fun i => .univ_pi (hm i)) hW]
  have (i : Fin s) : IsProbabilityMeasure (μd[|W i]) := cond_isProbabilityMeasure (hW i)
  have (i : Fin s) (j : Fin d) : IsProbabilityMeasure (μ[|C i j]) := cond_isProbabilityMeasure (hpos i j)
  let R (i : Fin s) (j : Fin d) := atlas.rank (mask i j)
  let Pack (i : Fin s) (z : (j : Fin d) → Block (R i j)) : Block (formatMaskWidth atlas mask i) :=
    fun k => let j := (formatMaskSlots atlas (mask i)).symm k; z j.1 j.2
  have hPack (i : Fin s) : Measurable (Pack i) := Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  let Chart (i : Fin s) (j : Fin d) := (μ[|C i j]).map (atlas.pack (mask i j))
  have (i : Fin s) (j : Fin d) : IsProbabilityMeasure (Chart i j) :=
    by dsimp only [Chart]; infer_instance
  have hi (i : Fin s) : (μd[|W i]).map (formatMaskPack atlas (mask i)) =
      (Measure.pi (Chart i)).map (Pack i) := by
    have hlocal : Measurable (fun (x : Fin d → Block m) j => atlas.pack (mask i j) (x j)) :=
      Measurable.of_eval fun j => (hp _).comp (measurable_pi_apply j)
    change (μd[|W i]).map (Pack i ∘ fun x j => atlas.pack (mask i j) (x j)) = _
    rw [← Measure.map_map (hPack i) hlocal,
      format_chart_mask_product (fun _ : Fin d => μ) (C i) (hm i) (hpos i) _ (fun j => hp (mask i j))]
  rw [Measure.pi_map_pi (fun i => (format_mask_pack_measurable atlas hp (mask i)).aemeasurable)]
  simp only [hi]
  rw [← Measure.pi_map_pi (fun i => (hPack i).aemeasurable)]
  let split (x : Source (formatMaskRank atlas mask)) : (i : Fin s) → (j : Fin d) → Block (R i j) :=
    fun i j => formatMaskSplit atlas mask x (i,j)
  have hCurry : Measurable (fun (z : (ij : Fin s × Fin d) → Block (R ij.1 ij.2)) i j => z (i,j)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i,j)
  have hsplit : Measurable split := hCurry.comp (formatMaskSplit atlas mask).measurable
  have hmap : (Measure.pi (format_mask_conditional_law atlas μ mask)).map split =
      Measure.pi (fun i => Measure.pi (Chart i)) := by
    change (Measure.pi (fun l => Chart (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)).map
      ((fun (z : (ij : Fin s × Fin d) → Block (R ij.1 ij.2)) i j => z (i,j)) ∘
        formatMaskSplit atlas mask) = _
    rw [← Measure.map_map hCurry (formatMaskSplit atlas mask).measurable]
    change (((Measure.pi (fun l => Chart (finProdFinEquiv.symm l).1
      (finProdFinEquiv.symm l).2)).map (MeasurableEquiv.piCongrLeft
        (fun ij : Fin s × Fin d => Block (R ij.1 ij.2)) finProdFinEquiv.symm)).map _) = _
    rw [Measure.pi_map_piCongrLeft (finProdFinEquiv.symm : Fin (s*d) ≃ Fin s × Fin d)
      (fun ij => Chart ij.1 ij.2)]
    exact format_pi_currying Chart
  have hGroup : Measurable (fun (x : ∀ i j, Block (R i j)) i => Pack i (x i)) :=
    Measurable.of_eval fun i => (hPack i).comp (measurable_pi_apply i)
  rw [← hmap]
  exact Measure.map_map hGroup hsplit
end Network
