import Network.FormatGeometry

namespace Network

open Set MeasureTheory

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- All ports of a frozen execution trace, including its actual source
    encoders and downstream functions. Each trace can have a different
    source-wire assignment within the fixed topology and widths. -/
structure FormatTameTrace (G : Topology s n) (d : Fin s → ℕ) (b : Fin n → ℕ) where
  layout : SourceLayout G
  downstream : Analog G d b
  geometry : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G layout)
  projection : FormatProjectionTheory G layout downstream geometry
  encode : ∀ i, Block (d i) → WireBlock G layout d b i
  measurable : ∀ i, Measurable (encode i)

def FormatTameTrace.exactSet (τ : FormatTameTrace G d b) : Set (Source d) :=
  {x | ∀ v i (h : G.demand v = some i),
    run G (formatSeparate G τ.layout τ.downstream τ.encode) x v = wanted G h x}

theorem format_actual_trace_linear (μ : (i : Fin s) → Measure (Block (d i)))
    [∀ i, IsProbabilityMeasure (μ i)] (tr : ℕ → FormatTameTrace G d b)
    {Win : Set (Source d)} (hWin : Measure.pi μ Win ≠ 0)
    (hcover : Win ⊆ ⋃ t, (tr t).exactSet G)
    (hμ : ∀ t i A, (tr t).projection.rawSmall i A → μ i A = 0) :
    ∃ t, Measure.pi μ (Win ∩ (tr t).exactSet G) ≠ 0 ∧
      ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  obtain ⟨t,ht⟩ := format_positive_trace (Measure.pi μ) hWin (fun t => (tr t).exactSet G) hcover
  have hpos : Measure.pi μ ((tr t).exactSet G) ≠ 0 := fun hz =>
    ht (measure_mono_null inter_subset_right hz)
  exact ⟨t,ht,format_tame_positive_borel G (tr t).layout (tr t).downstream (tr t).geometry
    (tr t).projection μ (tr t).encode (tr t).measurable (hμ t) hpos⟩

#print axioms Network.format_actual_trace_linear

end Network
