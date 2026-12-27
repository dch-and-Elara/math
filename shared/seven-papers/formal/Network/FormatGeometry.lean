import Network.FormatFiber

namespace Network

open Set MeasureTheory ProbabilityTheory Filter
open scoped _root_.Topology ENNReal

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

abbrev FormatGraphSpace := FormatGraph G (d := d) (b := b) L

def FormatFiniteCellCovered {X : Type*} (C : Set (FormatCell X)) (c : FormatCell X)
    (A : Set X) : Prop :=
  ∃ T : Finset (FormatCell X),
    (∀ t ∈ T, t ∈ C ∧ t.dim < c.dim ∧ t.carrier ⊆ c.carrier) ∧ A ⊆ ⋃ t ∈ T, t.carrier

theorem format_finite_cell_covered {X : Type*} {C : Set (FormatCell X)} {c : FormatCell X}
    {A : Set X} (h : FormatFiniteCellCovered C c A) : FormatCellCovered C c A := by
  classical
  obtain ⟨T, hT, hA⟩ := h
  let e := Fintype.equivFin T
  let U (k : ℕ) := if hk : k < Fintype.card T then (e.symm ⟨k,hk⟩).val.carrier else ∅
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hA hx)
    let i := e ⟨t,ht⟩
    exact mem_iUnion.mpr ⟨i.val, by simpa only [U, dite_eq_left i.isLt, Fin.eta, i, Equiv.symm_apply_apply] using hxt⟩
  · intro k
    by_cases hk : k < Fintype.card T
    · let t := e.symm ⟨k,hk⟩
      exact Or.inr ⟨t.val, (hT _ t.property).1, (hT _ t.property).2.1,
        (hT _ t.property).2.2, by simp only [U, dite_eq_left hk, t, subset_refl]⟩
    · exact Or.inl (dite_eq_right hk)

/-- Cell decomposition and relative interior data for one fixed language.
    The relative boundary field is the usual dimension drop in a product
    of cells. `decompose` decomposes a single definable subset of a cell.
    Neither theorem involves measures or a communication code. -/
structure FormatCellTheory (X : Fin s → Type*) [∀ i, MeasurableSpace (X i)]
    [∀ i, TopologicalSpace (X i)] where
  fibers : FormatFiberTheory X
  cells : (i : Fin s) → Set (FormatCell (X i))
  whole : ∀ i, ∃ c ∈ cells i, c.carrier = univ
  measurable : ∀ i c, c ∈ cells i → MeasurableSet c.carrier
  decompose : ∀ i c, c ∈ cells i → ∀ A, A ⊆ c.carrier → fibers.localDef i A →
    fibers.localDim i A < c.dim → FormatFiniteCellCovered (cells i) c A
  boundary : ∀ (c : (i : Fin s) → FormatCell (X i)), (∀ i, c i ∈ cells i) →
    ∀ R, fibers.productDef id R →
    let V := univ.pi fun i => (c i).carrier
    let A := (R ∩ V) \ interior (R ∪ Vᶜ)
    fibers.productDef id A ∧ fibers.productDim id A < ∑ i, ((c i).dim : ℤ)

theorem format_cell_boundary_finite {X : Fin s → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, TopologicalSpace (X i)] (T : FormatCellTheory X)
    (c : (i : Fin s) → FormatCell (X i)) (hc : ∀ i, c i ∈ T.cells i)
    {R : Set ((i : Fin s) → X i)} (hR : T.fibers.productDef id R) :
    let V := univ.pi fun i => (c i).carrier
    FormatSmall (fun i => FormatFiniteCellCovered (T.cells i) (c i)) ((R ∩ V) \ interior (R ∪ Vᶜ)) := by
  obtain ⟨hm, hd⟩ := T.boundary c hc R hR
  apply format_small_mono _ (format_small_of_dimension T.fibers (fun i => (c i).carrier)
    (fun i => (c i).dim) id hm (fun _ hx => hx.1.2) hd)
  exact fun i A h => T.decompose i (c i) (hc i) A h.1 h.2.1 h.2.2

/-- The geometry of separate raw projections and realized downstream
    maps. `Section` records admissibility in the same language. The small
    image alternative uses smooth cylindrical cells ordered with raw
    coordinates first, so their projections are everywhere submersive onto
    the raw cell.
    The regular locus uses smooth cell decomposition and the constant-rank
    theorem for the actual parent tuples, including authorized raw ports. -/
structure FormatProjectionTheory (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L)) where
  rawSmall : (i : Fin s) → Set (Block (d i)) → Prop
  rawSmall_empty : ∀ i, rawSmall i ∅
  rawSmall_union : ∀ i A B, rawSmall i A → rawSmall i B → rawSmall i (A ∪ B)
  rawSmall_measurable : ∀ i A, rawSmall i A → MeasurableSet A
  Section : (i : Fin s) → (Block (d i) → WireBlock G L d b i) → Prop
  relation : T.fibers.productDef id (formatRelation G L f)
  projection : ∀ i c, c ∈ T.cells i →
    (∃ E, rawSmall i E ∧ c.carrier ⊆ Prod.fst ⁻¹' E) ∨
    (∀ z ∈ c.carrier, ∃ g, Section i g ∧ ContinuousAt g z.1 ∧
      g z.1 = z.2 ∧ ∀ᶠ x in 𝓝 z.1, (x,g x) ∈ c.carrier)
  regular : ∀ enc, (∀ i, Section i (enc i)) → ∀ V : Set (Source d), IsOpen V → V.Nonempty →
    ∃ z ∈ V, FormatRegularPoint G (formatSeparate G L f enc) z

theorem format_tame_positive_graph (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (ν : (i : Fin s) → Measure (FormatGraphSpace (d := d) (b := b) G L i))
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i A, P.rawSmall i A → (ν i).map Prod.fst A = 0)
    (hpos : Measure.pi ν (formatRelation G L f) ≠ 0) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  obtain ⟨c, hc, hwin⟩ := format_positive_interior ν T.cells T.whole hpos
    (fun c hc => format_small_mono (fun _ _ => format_finite_cell_covered)
      (format_cell_boundary_finite T c hc P.relation))
  have hproj (i : Fin s) : ∃ E, P.rawSmall i E ∧
      ∀ z ∈ (c i).carrier, z.1 ∉ E → ∃ g, P.Section i g ∧ ContinuousAt g z.1 ∧
        g z.1 = z.2 ∧ ∀ᶠ x in 𝓝 z.1, (x,g x) ∈ (c i).carrier := by
    rcases P.projection i (c i) (hc i) with ⟨E,hE,hsub⟩ | h
    · exact ⟨E,hE,fun z hz hne => (hne (hsub hz)).elim⟩
    · exact ⟨∅,P.rawSmall_empty i,fun z hz _ => h z hz⟩
  choose E hE hsect using hproj
  obtain ⟨z, hz, hzE⟩ := format_good_graph_point G L ν hwin E
    (fun i => P.rawSmall_measurable i _ (hE i)) (fun i => hν i _ (hE i))
  choose enc he hcont hval hlocal using fun i => hsect i (z i) (hz.1.2 i (mem_univ i)) (hzE i)
  exact format_exact_open_to_linear G _ (format_local_sections G L f _ hz.2 enc hcont hval hlocal)
    (P.regular enc he)

theorem format_tame_positive_borel (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (μ : (i : Fin s) → Measure (Block (d i))) [∀ i, IsProbabilityMeasure (μ i)]
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (hm : ∀ i, Measurable (enc i)) (hμ : ∀ i A, P.rawSmall i A → μ i A = 0)
    (hpos : Measure.pi μ {x | ∀ v i (h : G.demand v = some i),
      run G (formatSeparate G L f enc) x v = wanted G h x} ≠ 0) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  let ν := formatGraphLaw G L μ enc
  have (i : Fin s) : IsProbabilityMeasure (ν i) := ⟨by
    change formatGraphLaw G L μ enc i univ = 1
    have hi : Measurable (fun x : Block (d i) => (x, enc i x)) := measurable_id.prodMk (hm i)
    rw [formatGraphLaw, Measure.map_apply hi MeasurableSet.univ]
    simp⟩
  apply format_tame_positive_graph G L f T P ν
  · intro i A hA
    rw [formatGraphLaw_raw G L μ enc hm]
    exact hμ i A hA
  · rw [formatGraphLaw_success G L μ enc hm f (T.fibers.productMeasurable P.relation)]
    exact hpos

theorem format_tame_ae_graph (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (ν : (i : Fin s) → Measure (FormatGraphSpace (d := d) (b := b) G L i))
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i A, P.rawSmall i A → (ν i).map Prod.fst Aᶜ ≠ 0)
    (hwin : Measure.pi ν (formatRelation G L f)ᶜ = 0) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  have hwhole (i : Fin s) : ∃ c ∈ T.cells i, FormatFullOn (ν i) Prod.fst (P.rawSmall i) c.carrier := by
    obtain ⟨c,hc,he⟩ := T.whole i
    refine ⟨c,hc,fun A hA => ?_⟩
    rw [he, sdiff_eq, univ_inter, ← preimage_compl, ← Measure.map_apply measurable_fst
      (P.rawSmall_measurable i A hA).compl]
    exact hν i A hA
  choose c hc hfull hpos _ hmin using fun i => format_minimum_full_cell (ν i) Prod.fst
    (P.rawSmall i) (P.rawSmall_empty i) (P.rawSmall_union i) (T.cells i) (T.measurable i) (hwhole i)
  have hlocal (i : Fin s) (z) (hz : z ∈ (c i).carrier) :
      ∃ g, P.Section i g ∧ ContinuousAt g z.1 ∧ g z.1 = z.2 ∧
        ∀ᶠ x in 𝓝 z.1, (x,g x) ∈ (c i).carrier := by
    rcases P.projection i (c i) (hc i) with ⟨E,hE,hsub⟩ | h
    · have hs : (c i).carrier \ Prod.fst ⁻¹' E = ∅ := sdiff_eq_empty.mpr hsub
      exact (hfull i E hE (by rw [hs, measure_empty])).elim
    · exact h z hz
  obtain ⟨z, hzC, hz⟩ := format_ae_interior ν (fun i => (c i).carrier)
    (fun i => T.measurable i _ (hc i)) hpos
    (fun i => FormatFiniteCellCovered (T.cells i) (c i))
    (fun i _ ⟨V,hV,hsub⟩ => hmin i _ ⟨V,fun t ht => ⟨(hV t ht).1,(hV t ht).2.1⟩,hsub⟩)
    _ hwin (format_cell_boundary_finite T c hc P.relation)
  choose enc he hcont hval hC using fun i => hlocal i (z i) (hzC i (mem_univ i))
  exact format_exact_open_to_linear G _ (format_local_sections G L f _ hz enc hcont hval hC)
    (P.regular enc he)

theorem format_tame_ae_borel (f : Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (μ : (i : Fin s) → Measure (Block (d i))) [∀ i, IsProbabilityMeasure (μ i)]
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (hm : ∀ i, Measurable (enc i)) (hμ : ∀ i A, P.rawSmall i A → μ i Aᶜ ≠ 0)
    (hex : ∀ᵐ x ∂Measure.pi μ, ∀ v i (h : G.demand v = some i),
      run G (formatSeparate G L f enc) x v = wanted G h x) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  let ν := formatGraphLaw G L μ enc
  have (i : Fin s) : IsProbabilityMeasure (ν i) := ⟨by
    change formatGraphLaw G L μ enc i univ = 1
    have hi : Measurable (fun x : Block (d i) => (x, enc i x)) := measurable_id.prodMk (hm i)
    rw [formatGraphLaw, Measure.map_apply hi MeasurableSet.univ]
    simp⟩
  apply format_tame_ae_graph G L f T P ν
  · intro i A hA
    rw [formatGraphLaw_raw G L μ enc hm]
    exact hμ i A hA
  · let e (i : Fin s) (x : Block (d i)) := (x, enc i x)
    have he (i : Fin s) : Measurable (e i) := measurable_id.prodMk (hm i)
    have hem : Measurable (fun (x : Source d) i => e i (x i)) :=
      Measurable.of_eval fun i => (he i).comp (measurable_pi_apply i)
    change Measure.pi (fun i => (μ i).map (e i)) _ = 0
    rw [← Measure.pi_map_pi (fun i => (he i).aemeasurable),
      Measure.map_apply hem (T.fibers.productMeasurable P.relation).compl]
    apply ae_iff.mp
    filter_upwards [hex] with x hx
    exact (format_relation_iff G L f enc x).mpr hx

#print axioms Network.format_tame_positive_borel
#print axioms Network.format_tame_ae_graph
#print axioms Network.format_tame_ae_borel

end Network
