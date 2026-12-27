import Network.FormatProduct
import Network.FormatSections

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology

variable {s : ℕ} {X : Fin s → Type*} [∀ i, MeasurableSpace (X i)]
  [∀ i, TopologicalSpace (X i)]

/-- A cell is accompanied by its dimension in the given decomposition. -/
structure FormatCell (X : Type*) where
  carrier : Set X
  dim : ℕ

/-- Sets covered by lower-dimensional cells within the chosen carrier.
    Empty entries allow padding finite decompositions, also in dimension zero. -/
def FormatCellCovered {X : Type*} (C : Set (FormatCell X)) (c : FormatCell X) (A : Set X) : Prop :=
  ∃ U : ℕ → Set X, A ⊆ ⋃ k, U k ∧
    ∀ k, U k = ∅ ∨ ∃ t ∈ C, t.dim < c.dim ∧ t.carrier ⊆ c.carrier ∧ U k ⊆ t.carrier

/-- A measure-positive rectangle of minimal total cell dimension gives positive
    mass to the relative interior of success. The geometric input is the
    dimension/fiber certificate for the relative boundary. -/
theorem format_positive_interior
    (μ : (i : Fin s) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : (i : Fin s) → Set (FormatCell (X i))) (hwhole : ∀ i, ∃ c ∈ C i, c.carrier = univ)
    {R : Set (∀ i, X i)} (hpos : Measure.pi μ R ≠ 0)
    (hboundary : ∀ (c : (i : Fin s) → FormatCell (X i)), (∀ i, c i ∈ C i) →
      let V := univ.pi fun i => (c i).carrier
      FormatSmall (fun i => FormatCellCovered (C i) (c i)) ((R ∩ V) \ interior (R ∪ Vᶜ))) :
    ∃ c : (i : Fin s) → FormatCell (X i), (∀ i, c i ∈ C i) ∧
      let V := univ.pi fun i => (c i).carrier
      Measure.pi μ ((R ∩ V) ∩ interior (R ∪ Vᶜ)) ≠ 0 := by
  classical
  let ν := Measure.pi μ
  let W (c : (i : Fin s) → FormatCell (X i)) := univ.pi fun i => (c i).carrier
  let d (c : (i : Fin s) → FormatCell (X i)) := ∑ i, (c i).dim
  let P (q : ℕ) := ∃ c, (∀ i, c i ∈ C i) ∧ d c = q ∧ ν (R ∩ W c) ≠ 0
  choose a ha he using hwhole
  have hinit : ∃ q, P q := by
    refine ⟨d a, a, ha, rfl, ?_⟩
    simpa [W, he, ν] using hpos
  obtain ⟨c, hc, hd, hcpos⟩ := Nat.find_spec hinit
  refine ⟨c, hc, ?_⟩
  let V := W c
  let B := (R ∩ V) \ interior (R ∪ Vᶜ)
  have hb0 : ν B = 0 := by
    by_contra hb
    obtain ⟨i, A, _, ⟨U, hA, hU⟩, hB⟩ :=
      format_small_has_cylinder μ _ ν le_rfl (hboundary c hc) hb
    have hUnion : B ∩ (Function.eval i ⁻¹' A) ⊆
        ⋃ k, B ∩ (Function.eval i ⁻¹' U k) := by
      intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hA hx.2)
      exact mem_iUnion.mpr ⟨k, hx.1, hk⟩
    obtain ⟨k, hk⟩ : ∃ k, ν (B ∩ (Function.eval i ⁻¹' U k)) ≠ 0 := by
      by_contra! hn
      exact hB (measure_mono_null hUnion (measure_iUnion_null hn))
    obtain ⟨t, ht, hdim, _, htU⟩ := (hU k).resolve_left (fun h => hk (by simp [h]))
    let a' : (i : Fin s) → FormatCell (X i) := Function.update c i t
    have ha' (j : Fin s) : a' j ∈ C j := by
      by_cases h : j = i
      · subst j
        simpa [a'] using ht
      · simpa [a', Function.update_of_ne h] using hc j
    have hd' : d a' < d c := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : j = i
        · subst j
          simpa [a'] using hdim.le
        · simp [a', Function.update_of_ne h]
      · exact ⟨i, Finset.mem_univ i, by simpa [a'] using hdim⟩
    have hs : B ∩ (Function.eval i ⁻¹' U k) ⊆ R ∩ W a' := by
      intro x hx
      refine ⟨hx.1.1.1, fun j hj => ?_⟩
      by_cases h : j = i
      · subst j
        simpa [a'] using htU hx.2
      · simpa [a', Function.update_of_ne h] using hx.1.1.2 j hj
    have hap : ν (R ∩ W a') ≠ 0 := fun hz => hk (measure_mono_null hs hz)
    exact Nat.find_min hinit (hd'.trans_eq hd) ⟨a', ha', rfl, hap⟩
  change ν ((R ∩ V) ∩ interior (R ∪ Vᶜ)) ≠ 0
  intro hz
  have hsub : R ∩ V ⊆ B ∪ ((R ∩ V) ∩ interior (R ∪ Vᶜ)) := by
    intro x hx
    by_cases hi : x ∈ interior (R ∪ Vᶜ)
    · exact Or.inr ⟨hx, hi⟩
    · exact Or.inl ⟨hx, hi⟩
  exact hcpos (measure_mono_null hsub (measure_union_null hb0 hz))

variable {n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

/-- Remove the projection-critical loci by their raw marginal nullity and
    choose a point in the interior of successful execution. -/
theorem format_good_graph_point
    (μ : (i : Fin s) → Measure (Block (d i) × WireBlock G L d b i))
    [∀ i, IsProbabilityMeasure (μ i)]
    {P : Set ((i : Fin s) → Block (d i) × WireBlock G L d b i)}
    (hP : Measure.pi μ P ≠ 0)
    (E : (i : Fin s) → Set (Block (d i)))
    (hEm : ∀ i, MeasurableSet (E i)) (hE : ∀ i, (μ i).map Prod.fst (E i) = 0) :
    ∃ z ∈ P, ∀ i, (z i).1 ∉ E i := by
  classical
  have hcast (i : Fin s) : Measure.pi μ (Function.eval i ⁻¹' (Prod.fst ⁻¹' E i)) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply i) (measurable_fst (hEm i)),
      Measure.pi_map_eval]
    have he : μ i (Prod.fst ⁻¹' E i) = 0 :=
      (Measure.map_apply measurable_fst (hEm i)).symm.trans (hE i)
    simp [he]
  by_contra! hh
  have hs : P ⊆ ⋃ i, Function.eval i ⁻¹' (Prod.fst ⁻¹' E i) := by
    intro z hz
    obtain ⟨i, hi⟩ := hh z hz
    exact mem_iUnion.mpr ⟨i, hi⟩
  exact hP (measure_mono_null hs (measure_iUnion_null hcast))

/-- Through an interior point choose the separately supplied continuous raw
    sections and shrink their domains together. -/
theorem format_local_sections (f : Analog G d b)
    (C : (i : Fin s) → Set (Block (d i) × WireBlock G L d b i))
    {z : (i : Fin s) → Block (d i) × WireBlock G L d b i}
    (hz : z ∈ interior (formatRelation G L f ∪ (univ.pi C)ᶜ))
    (enc : ∀ i, Block (d i) → WireBlock G L d b i)
    (henc : ∀ i, ContinuousAt (enc i) (z i).1)
    (hval : ∀ i, enc i (z i).1 = (z i).2)
    (hC : ∀ i, ∀ᶠ x in 𝓝 (z i).1, (x, enc i x) ∈ C i) :
    ∀ᶠ x : Source d in 𝓝 (fun i => (z i).1 : Source d),
      ∀ v i (h : G.demand v = some i),
        run G (formatSeparate G L f enc) x v = wanted G h x := by
  let F (x : Source d) := fun i => (x i, enc i (x i))
  let x₀ : Source d := fun i => (z i).1
  have hF : ContinuousAt F x₀ := by
    apply continuousAt_pi.mpr
    intro i
    refine (continuousAt_apply i x₀).prodMk ?_
    exact (henc i).comp_of_eq (continuousAt_apply i x₀) rfl
  have hfz : F x₀ = z := funext fun i => Prod.ext rfl (hval i)
  have hnear : ∀ᶠ x in 𝓝 x₀, F x ∈ formatRelation G L f ∪ (univ.pi C)ᶜ := by
    apply hF
    rw [hfz]
    exact mem_interior_iff_mem_nhds.mp hz
  have hc : ∀ᶠ x in 𝓝 x₀, ∀ i, F x i ∈ C i := by
    rw [Filter.eventually_all]
    intro i
    exact continuousAt_apply i x₀ (hC i)
  filter_upwards [hnear, hc] with x hx hcx
  apply (format_relation_iff G L f enc x).mp
  exact hx.resolve_right (fun hn => hn (fun i _ => hcx i))

#print axioms Network.format_positive_interior
#print axioms Network.format_good_graph_point
#print axioms Network.format_local_sections

end Network
