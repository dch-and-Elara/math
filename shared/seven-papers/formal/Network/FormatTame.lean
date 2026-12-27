import Network.FormatInterior

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

abbrev FormatGraph (i : Fin s) := Block (d i) × WireBlock G L d b i

/-- Independent joint raw/encoder-wire laws, including deterministic Borel
    encoders as a special case. -/
noncomputable def formatGraphLaw (μ : (i : Fin s) → Measure (Block (d i)))
    (enc : ∀ i, Block (d i) → WireBlock G L d b i) (i : Fin s) :
    Measure (FormatGraph G (d := d) (b := b) L i) :=
  (μ i).map fun x => (x, enc i x)

theorem formatGraphLaw_raw (μ : (i : Fin s) → Measure (Block (d i)))
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (hm : ∀ i, Measurable (enc i)) (i : Fin s) :
    (formatGraphLaw G L μ enc i).map Prod.fst = μ i := by
  have he : Measurable (fun x : Block (d i) => (x, enc i x)) :=
    measurable_id.prodMk (hm i)
  rw [formatGraphLaw, Measure.map_map measurable_fst he]
  exact Measure.map_id

theorem formatGraphLaw_success (μ : (i : Fin s) → Measure (Block (d i)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (hm : ∀ i, Measurable (enc i)) (f : Analog G d b)
    (hR : MeasurableSet (formatRelation G L f)) :
    Measure.pi (formatGraphLaw G L μ enc) (formatRelation G L f) =
      Measure.pi μ {x | ∀ v i (h : G.demand v = some i),
        run G (formatSeparate G L f enc) x v = wanted G h x} := by
  let e (i : Fin s) (x : Block (d i)) := (x, enc i x)
  have he (i : Fin s) : Measurable (e i) := measurable_id.prodMk (hm i)
  change Measure.pi (fun i => (μ i).map (e i)) (formatRelation G L f) = _
  have hm' : Measurable (fun (x : Source d) (i : Fin s) => e i (x i)) :=
    Measurable.of_eval fun i => (he i).comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi (fun i => (he i).aemeasurable), Measure.map_apply hm' hR]
  congr 1
  ext x
  exact format_relation_iff G L f enc x

/-- This form of the positive-success theorem separates its geometric inputs.
    The boundary certificate comes from the dimension/fiber theorem. Good
    points admit local sections of the raw projection by the submersion
    theorem. The result holds for arbitrary randomized separate encoders. -/
theorem format_positive_open_execution (f : Analog G d b)
    (μ : (i : Fin s) → Measure (FormatGraph G (d := d) (b := b) L i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : (i : Fin s) → Set (FormatCell (FormatGraph G (d := d) (b := b) L i)))
    (hwhole : ∀ i, ∃ c ∈ C i, c.carrier = univ)
    (hpos : Measure.pi μ (formatRelation G L f) ≠ 0)
    (hboundary : ∀ (c : (i : Fin s) → FormatCell (FormatGraph G (d := d) (b := b) L i)),
      (∀ i, c i ∈ C i) →
      let V := univ.pi fun i => (c i).carrier
      let R := formatRelation G L f
      FormatSmall (fun i => FormatCellCovered (C i) (c i)) ((R ∩ V) \ interior (R ∪ Vᶜ)))
    (E : (i : Fin s) → FormatCell (FormatGraph G (d := d) (b := b) L i) → Set (Block (d i)))
    (hEm : ∀ i c, c ∈ C i → MeasurableSet (E i c))
    (hE : ∀ i c, c ∈ C i → (μ i).map Prod.fst (E i c) = 0)
    (hlocal : ∀ i c, c ∈ C i → ∀ z ∈ c.carrier, z.1 ∉ E i c →
      ∃ g : Block (d i) → WireBlock G L d b i,
        ContinuousAt g z.1 ∧ g z.1 = z.2 ∧ ∀ᶠ x in 𝓝 z.1, (x, g x) ∈ c.carrier) :
    ∃ (enc : ∀ i, Block (d i) → WireBlock G L d b i) (x : Source d),
      ∀ᶠ y in 𝓝 x, ∀ v i (h : G.demand v = some i),
        run G (formatSeparate G L f enc) y v = wanted G h y := by
  obtain ⟨c, hc, hp⟩ := format_positive_interior μ C hwhole hpos hboundary
  obtain ⟨z, hz, hzE⟩ := format_good_graph_point G L μ hp (fun i => E i (c i))
    (fun i => hEm i (c i) (hc i)) (fun i => hE i (c i) (hc i))
  choose enc henc hval hC using fun i =>
    hlocal i (c i) (hc i) (z i) (hz.1.2 i (mem_univ i)) (hzE i)
  exact ⟨enc, fun i => (z i).1, format_local_sections G L f _ hz.2 enc henc hval hC⟩

/-- A regular execution point has differentiable realized wire maps and
    local fiber parametrizations for the actual input tuples. -/
def FormatRegularPoint (f : Analog G d b) (x : Source d) : Prop :=
  ∃ D : (v : Fin n) → Source d →L[ℝ] Block (outputDim G d b v),
    (∀ v, HasFDerivAt (fun y => run G f y v) (D v) x) ∧
    ∀ v, FormatFiberTangents (fun y => ports G v y (run G f y))
      (formatPortDerivative G D v) x

/-- Exactness on an open raw domain and the local constant-rank data supplied
    at some point of every open set imply same-width linear feasibility. -/
theorem format_exact_open_to_linear (f : Analog G d b) {x : Source d}
    (h : ∀ᶠ y in 𝓝 x, ∀ v i (h : G.demand v = some i),
        run G f y v = wanted G h y)
    (hregular : ∀ U : Set (Source d), IsOpen U → U.Nonempty →
      ∃ z ∈ U, FormatRegularPoint G f z) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  obtain ⟨U, hU, hUopen, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨z, hz, D, hD, hF⟩ := hregular U hUopen ⟨x, hx⟩
  exact format_linearize_fibers G f D hD hF
    (Filter.mem_of_superset (hUopen.mem_nhds hz) hU)

/-- Countably many actual trace events can be handled by selecting a trace
    with positive mass from their simultaneous-success union. -/
theorem format_positive_trace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Win : Set Ω} (hWin : μ Win ≠ 0) (Trace : ℕ → Set Ω)
    (hcover : Win ⊆ ⋃ k, Trace k) :
    ∃ k, μ (Win ∩ Trace k) ≠ 0 := by
  by_contra! h
  have hs : Win ⊆ ⋃ k, Win ∩ Trace k := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨k, hx, hk⟩
  exact hWin (measure_mono_null hs (measure_iUnion_null h))

#print axioms Network.format_exact_open_to_linear
#print axioms Network.formatGraphLaw_success
#print axioms Network.format_positive_open_execution
#print axioms Network.format_positive_trace

end Network
