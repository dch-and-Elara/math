import Network.FormatTame
import Network.FormatFull
import Network.FormatGrid

namespace Network

open Set MeasureTheory ProbabilityTheory Filter
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

/-- Geometry used to turn homogeneous rectangles into a real-linear
    realization. The sections are supplied individually by projection
    geometry. Regular points are supplied by smooth cell decomposition and
    the local constant rank theorem for the resulting maps. -/
theorem format_rectangle_linear (f : Analog G d b)
    (C : (i : Fin s) → Set (FormatGraph G (d := d) (b := b) L i))
    (hR : univ.pi C ⊆ formatRelation G L f)
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (U : (i : Fin s) → Set (Block (d i)))
    (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hsect : ∀ i x, x ∈ U i → (x, enc i x) ∈ C i)
    (hregular : ∀ V : Set (Source d), IsOpen V → V.Nonempty →
      ∃ z ∈ V, FormatRegularPoint G (formatSeparate G L f enc) z) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  choose x hx using hne
  have hV : IsOpen (univ.pi U) := isOpen_set_pi finite_univ fun i _ => hU i
  have hxV : x ∈ univ.pi U := fun i _ => hx i
  exact format_exact_open_to_linear G (formatSeparate G L f enc) (x := x)
    (Filter.mem_of_superset (hV.mem_nhds hxV) (format_sections_exact G L f C hR U enc hsect)) hregular

/-- An almost-sure execution supported by independently conditioned full
    cells transfers to the original finite DAG. This starts from the chosen
    full-rank cells and only uses their corresponding local sections. -/
theorem format_full_cells_to_linear (f : Analog G d b)
    (μ : (i : Fin s) → Measure (FormatGraph G (d := d) (b := b) L i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (C : (i : Fin s) → Set (FormatGraph G (d := d) (b := b) L i))
    (hm : ∀ i, MeasurableSet (C i)) (hpos : ∀ i, μ i (C i) ≠ 0)
    (Small : (i : Fin s) → Set (FormatGraph G (d := d) (b := b) L i) → Prop)
    (hfull : ∀ i A, Small i A → (μ i)[Aᶜ | C i] ≠ 0)
    (hR : Measure.pi μ (formatRelation G L f)ᶜ = 0)
    (hboundary : FormatSmall Small ((formatRelation G L f ∩ univ.pi C) \
      interior (formatRelation G L f ∪ (univ.pi C)ᶜ)))
    (hlocal : ∀ i z, z ∈ C i → ∃ g : Block (d i) → WireBlock G L d b i,
      ContinuousAt g z.1 ∧ g z.1 = z.2 ∧ ∀ᶠ x in nhds z.1, (x, g x) ∈ C i)
    (hregular : ∀ (enc : ∀ i, Block (d i) → WireBlock G L d b i)
      (V : Set (Source d)), IsOpen V → V.Nonempty →
      ∃ z ∈ V, FormatRegularPoint G (formatSeparate G L f enc) z) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  obtain ⟨z, hzC, hz⟩ := format_ae_interior μ C hm hpos Small hfull _ hR hboundary
  choose enc he hval hC using fun i => hlocal i (z i) (hzC i (mem_univ i))
  exact format_exact_open_to_linear G _ (format_local_sections G L f C hz enc he hval hC)
    (hregular enc)

/-- Extract no positive success on a grid once large homogeneous
    rectangles yield real-linear feasibility. The only format input here
    is the marginal estimate on thin projections of the selected families. -/
theorem format_grid_obstruction
    {Z : Fin s → Type*} [∀ i, MeasurableSpace (Z i)]
    (μ : (i : Fin s) → Measure (Z i)) [∀ i, IsProbabilityMeasure (μ i)]
    (π : ∀ i, Z i → Block (d i)) (hπ : ∀ i, Measurable (π i))
    (R : Set ((i : Fin s) → Z i))
    (hno : ¬ ∃ g : Linear G d b, Exact G univ (fun v => g v))
    {η δ ε : NNReal} (hδε : ε < δ)
    (hrect : (η : ℝ≥0∞) ≤ Measure.pi μ R →
      ∃ C : (i : Fin s) → Set (Z i), (∀ i, MeasurableSet (π i '' C i)) ∧
        univ.pi C ⊆ R ∧ ∀ i, (δ : ℝ≥0∞) ≤ μ i (C i))
    (hlinear : ∀ C : (i : Fin s) → Set (Z i), univ.pi C ⊆ R →
      (∀ i, (interior (π i '' C i)).Nonempty) →
      ∃ g : Linear G d b, Exact G univ (fun v => g v))
    (hthin : ∀ C : (i : Fin s) → Set (Z i), univ.pi C ⊆ R →
      ∀ i, interior (π i '' C i) = ∅ → (μ i).map (π i) (π i '' C i) ≤ (ε : ℝ≥0∞)) :
    Measure.pi μ R < (η : ℝ≥0∞) := by
  by_contra! hmass
  obtain ⟨C, hm, hC, hc⟩ := hrect hmass
  have hn : ¬ ∀ i, (interior (π i '' C i)).Nonempty := fun h => hno (hlinear C hC h)
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have he : interior (π i '' C i) = ∅ := hi
  have hsmall := hthin C hC i he
  rw [Measure.map_apply (hπ i) (hm i)] at hsmall
  have hpre : C i ⊆ π i ⁻¹' (π i '' C i) :=
    fun z hz => mem_image_of_mem (π i) hz
  have hh : (δ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := (hc i).trans ((measure_mono hpre).trans hsmall)
  exact (not_le_of_gt hδε) (ENNReal.coe_le_coe.mp hh)

#print axioms Network.format_grid_obstruction
#print axioms Network.format_rectangle_linear
#print axioms Network.format_full_cells_to_linear

end Network
