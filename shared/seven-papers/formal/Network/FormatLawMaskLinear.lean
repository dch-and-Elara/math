import Network.FormatLawMasks

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped _root_.Topology ENNReal

/-- Geometric inputs on finite real coordinate spaces in one language.
    The dimension assertion uses only regrouping of coordinates. Choice and
    regularity apply to arbitrary definable relations and maps, independent
    of the source law and success probabilities. -/
structure FormatLawRateGeometry {m : ℕ} (D : FormatDefinability) (T : FormatLawChartTheory m D) where
  fiber : {k : ℕ} → (r : Fin k → ℕ) → FormatFiberTheory (fun l => Block (r l))
  localThin : ∀ {k} (r : Fin k → ℕ) l E, (fiber r).localDef l E →
    (fiber r).localDim l E < r l → T.Small (r l) E
  measurable : ∀ {s} {w : Fin s → ℕ} {A : Set (Source w)}, D.Rel A → MeasurableSet A
  project : ∀ {s b} {w : Fin s → ℕ} {R : Set (Source w × Block b)},
    D.Rel R → D.Rel (Prod.fst '' R)
  regroup : ∀ {s d} {I : Type} (atlas : FormatSymbolAtlas (Block m) I) (mask : FormatMask I s d)
    (A : Set (Source (formatMaskWidth atlas mask))), D.Rel A →
    (fiber (formatMaskRank atlas mask)).productDef id ((formatMaskGather atlas mask) ⁻¹' A) ∧
    (interior A = ∅ → (fiber (formatMaskRank atlas mask)).productDim id
      ((formatMaskGather atlas mask) ⁻¹' A) < ∑ l, (formatMaskRank atlas mask l : ℤ))
  choice : ∀ {s b} {w : Fin s → ℕ} {R : Set (Source w × Block b)}, D.Rel R →
    ∃ F : Source w → Block b, D.Map F ∧ ∀ x ∈ Prod.fst '' R, (x,F x) ∈ R
  regular : ∀ {s b} {w : Fin s → ℕ} {S : SideInfo s} (g : FormatCentralDecoder S w b)
    (F : Source w → Block b), D.Map F → (∀ i, D.Map (g.decode i)) →
    ∀ V : Set (Source w), IsOpen V → V.Nonempty →
      ∃ x ∈ V, FormatRegularPoint (formatIndexTopology S) (formatCentralMap g F) x
  constant : ∀ {X Y : Type} (y : Y), D.Map (fun _ : X => y)
  linear : ∀ {s d b} {S : SideInfo s} (g : GraphLinearIndexCode S d b) i,
    D.Map (fun z => g.receive i z)
  metadata : ∀ {s d b} {S : SideInfo s} (i : Fin s) (q : FormatMetadataStrip), D.Rel
    {z : Block (1+b) × ((j : S i) → Fin d → Block m) | z.1 (Fin.castAdd b 0) ∈ q.region}

variable {s d b m : ℕ} {S : SideInfo s}

abbrev FormatLawCode (D : FormatDefinability) (f : IndexCode S d b (Block m) ℝ) : Prop :=
  ∀ i, FormatPiecewise D (f.decode i)

noncomputable abbrev formatLawBlock (s d : ℕ) (μ : Measure (Block m)) :=
  Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ))

def formatLawWin (f : IndexCode S d b (Block m) ℝ) : Set (Fin s → Fin d → Block m) :=
  {x | ∀ i, f.decode i (f.send x, fun j => x j) = x i}

private theorem format_fixed_piece {D : FormatDefinability}
    (f : IndexCode S d b (Block m) ℝ) (hf : FormatLawCode D f)
    (ν : Measure (Fin s → Fin d → Block m)) (hwin : ν (formatLawWin f) ≠ 0) :
    ∃ g : IndexCode S d b (Block m) ℝ, (∀ i, D.Map (g.decode i)) ∧ ν (formatLawWin g) ≠ 0 := by
  classical
  choose I hI U g hcover hdef using hf
  let (i : Fin s) : Countable (I i) := hI i
  let G (p : ∀ i, I i) : IndexCode S d b (Block m) ℝ := ⟨f.send,fun i => g i (p i)⟩
  by_contra! hn
  apply hwin
  apply measure_mono_null (t := ⋃ p, formatLawWin (G p)) _ (measure_iUnion_null fun p => hn (G p)
    (fun i => (hdef i (p i)).2.1))
  intro x hx
  choose p hp using fun i => hcover i (f.send x, fun j => x j)
  exact mem_iUnion.mpr ⟨p,fun i => ((hdef i (p i)).2.2 (hp i)).symm.trans (hx i)⟩

/-- A positive-success mask of the actual piecewise definable code gives
    an exact real-linear diagram of the original broadcast width. -/
theorem format_law_mask_linear {D : FormatDefinability} {T : FormatLawChartTheory m D}
    (H : FormatLawRateGeometry D T) (μ : Measure (Block m)) [IsProbabilityMeasure μ]
    (L : FormatLayeredAtlas D T μ) (f : IndexCode S d b (Block m) ℝ) (hf : FormatLawCode D f)
    (mask : FormatMask (ℕ × ℕ) s d)
    (hwin : formatLawBlock s d μ (formatLawWin f ∩
      (fun (x : Fin s → Fin d → Block m) i j => L.atlas.tag (x i j)) ⁻¹' {mask}) ≠ 0) :
    ∃ g : FormatHeterogeneousLinear S (formatMaskWidth L.atlas mask) b, FormatHeterogeneousExact g := by
  classical
  let A := L.atlas
  let ν := formatLawBlock s d μ
  let C (i : Fin s) (j : Fin d) := A.tag ⁻¹' {mask i j}
  let E := univ.pi fun i => univ.pi (C i)
  have hE : E = (fun (x : Fin s → Fin d → Block m) i j => A.tag (x i j)) ⁻¹' {mask} := by
    ext x
    simp [E,C,Set.mem_pi,funext_iff]
  have hEm : MeasurableSet E := .univ_pi fun i => .univ_pi fun j =>
    L.tag_measurable (measurableSet_singleton _)
  have hposE : ν E ≠ 0 := by
    intro hz
    apply hwin
    rw [← hE]
    exact measure_mono_null inter_subset_right hz
  have hc (i : Fin s) (j : Fin d) : μ (C i j) ≠ 0 := by
    simp only [ν,E,formatLawBlock,Measure.pi_pi] at hposE
    exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hposE i (Finset.mem_univ i))
      j (Finset.mem_univ j)
  have hpos : ν[|E] (formatLawWin f) ≠ 0 := by
    rw [cond_apply hEm,inter_comm,hE]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hwin
  obtain ⟨g,hg,hw⟩ := format_fixed_piece f hf _ hpos
  let pack := fun i => formatMaskPack A (mask i)
  let unpack := fun i => formatMaskUnpack A (mask i)
  let G := formatPullbackDecoder g pack unpack
  have hG (i : Fin s) : D.Map (G.decode i) := by
    apply D.comp _ (format_mask_pack_definable D A L.pack_definable (mask i))
    apply D.comp _ (hg i)
    apply D.pair D.fst
    apply D.tuple
    intro j
    exact D.comp (g := unpack j) (D.comp D.snd (D.eval j))
      (format_mask_unpack_definable D A L.unpack_definable (mask j))
  let R := Prod.fst '' FormatCentralFeasible G
  have hF := format_central_feasible_definable D G hG
  let ξ := format_mask_conditional_law A μ mask
  have hξ (l : Fin (s*d)) : IsProbabilityMeasure (ξ l) := by
    let ij := finProdFinEquiv.symm l
    have : IsProbabilityMeasure (μ[|C ij.1 ij.2]) := cond_isProbabilityMeasure (hc ij.1 ij.2)
    change IsProbabilityMeasure ((μ[|C ij.1 ij.2]).map (A.pack (mask ij.1 ij.2)))
    infer_instance
  have hinv : ∀ᵐ x ∂ν[|E], ∀ i, unpack i (pack i (x i)) = x i := by
    have hz : ν[|E] Eᶜ = 0 := by rw [cond_apply hEm,inter_compl_self,measure_empty,mul_zero]
    filter_upwards [mem_ae_iff.mpr hz] with x hx
    intro i
    apply format_mask_inverse
    exact fun j => hx i (mem_univ _) j (mem_univ _)
  have hmap : (ν[|E]).map (fun x i => pack i (x i)) = (Measure.pi ξ).map (formatMaskGather A mask) := by
    have hEe : E = {x | ∀ i j, A.tag (x i j) = mask i j} := by
      ext x; simp [E,C,Set.mem_pi]
    rw [hEe]
    exact format_mask_pushforward A μ L.tag_measurable L.pack_measurable mask hc
  have hthin (hR : interior R = ∅) : ((Measure.pi ξ).map (formatMaskGather A mask)) R = 0 := by
    obtain ⟨hdef,hdim⟩ := H.regroup A mask R (H.project hF)
    have hn := format_small_of_dimension (H.fiber (formatMaskRank A mask)) (fun _ => univ)
      (formatMaskRank A mask) id hdef (fun _ _ _ _ => mem_univ _) (hdim hR)
    have hz := format_small_null ξ _ (fun l U hU => by
      have hs := H.localThin (formatMaskRank A mask) l U hU.2.1 hU.2.2
      exact L.parameter_null _ _ hs ((H.fiber (formatMaskRank A mask)).localMeasurable hU.2.1)) hn
    have hm : Measurable (formatMaskGather A mask) := format_mask_gather_measurable A mask
    exact (Measure.map_apply hm (H.measurable (H.project hF))).trans hz
  obtain ⟨F,hFm,hFc⟩ := H.choice hF
  exact format_chart_mask_linear (ν[|E]) g pack unpack
    (fun i => format_mask_pack_measurable A L.pack_measurable (mask i)) hinv hw _ hmap hthin
    (fun _ => ⟨F,fun x hx => hFc x (interior_subset hx),H.regular G F hFm hG⟩)

#print axioms Network.format_law_mask_linear

end Network
