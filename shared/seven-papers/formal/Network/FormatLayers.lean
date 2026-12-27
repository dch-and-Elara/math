import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Denumerable

namespace Network

open Set MeasureTheory

variable {X : Type*}

/-- The permitted sets in one dimension layer. A layer can use countably many
    of them, even when that union is not itself definable. -/
def FormatCountableCover (P : Set X → Prop) (A : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ k, P (U k)) ∧ A = ⋃ k, U k

theorem formatCover_iUnion {P : Set X → Prop} {U : ℕ → Set X}
    (h : ∀ i, FormatCountableCover P (U i)) :
    FormatCountableCover P (⋃ i, U i) := by
  choose V hV he using h
  let e := Denumerable.eqv (ℕ × ℕ)
  refine ⟨fun k => V (e.symm k).1 (e.symm k).2, fun k => hV _ _, ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rw [he i, mem_iUnion] at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨e (i, j), by simpa using hj⟩
  · rintro ⟨k, hk⟩
    exact ⟨(e.symm k).1, by rw [he]; exact mem_iUnion.mpr ⟨_, hk⟩⟩

theorem formatCover_mono {P Q : Set X → Prop} (h : ∀ A, P A → Q A)
    {A : Set X} (hA : FormatCountableCover P A) : FormatCountableCover Q A := by
  obtain ⟨U, hU, rfl⟩ := hA
  exact ⟨U, fun k => h _ (hU k), rfl⟩

variable [MeasurableSpace X]

theorem formatCover_measurable {P : Set X → Prop} (hP : ∀ A, P A → MeasurableSet A)
    {A : Set X} (h : FormatCountableCover P A) : MeasurableSet A := by
  obtain ⟨U, hU, rfl⟩ := h
  exact MeasurableSet.iUnion fun k => hP _ (hU k)

/-- Attainment of the maximal mass of a countable union of small sets.
    The remainder of every allowed set is null. -/
theorem format_maximal_layer (μ : Measure X) [IsFiniteMeasure μ] {P : Set X → Prop}
    (hm : ∀ A, P A → MeasurableSet A) (he : P ∅) :
    ∃ L, FormatCountableCover P L ∧
      (∀ A, FormatCountableCover P A → μ A ≤ μ L) ∧
      (∀ A, FormatCountableCover P A → μ (A \ L) = 0) := by
  classical
  let H := {A : Set X // FormatCountableCover P A}
  have hE : FormatCountableCover P ∅ := ⟨fun _ => ∅, fun _ => he, by simp⟩
  let pick (q : ℚ) : H :=
    if h : ∃ A : H, (q : ℝ) < (μ A.val).toReal then h.choose else ⟨∅, hE⟩
  let e := Denumerable.eqv ℚ
  let L := ⋃ k : ℕ, (pick (e.symm k)).val
  have hL : FormatCountableCover P L := formatCover_iUnion fun k => (pick (e.symm k)).property
  have hmax (A : Set X) (hA : FormatCountableCover P A) : μ A ≤ μ L := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ L)).mp
    by_contra! h
    obtain ⟨q, hq, hqA⟩ := exists_rat_btwn h
    have hex : ∃ B : H, (q : ℝ) < (μ B.val).toReal := ⟨⟨A, hA⟩, hqA⟩
    have hqB : (q : ℝ) < (μ (pick q).val).toReal := by
      simpa [pick, dite_eq_left hex] using hex.choose_spec
    have hs : (pick q).val ⊆ L := by
      simpa [L] using subset_iUnion (fun k : ℕ => (pick (e.symm k)).val) (e q)
    exact (not_lt_of_ge (ENNReal.toReal_mono (measure_ne_top μ L) (measure_mono hs)))
      (hq.trans hqB)

  refine ⟨L, hL, hmax, fun A hA => ?_⟩
  have hc : FormatCountableCover P (A ∪ L) := by
    let U : ℕ → Set X := fun i => if i = 0 then A else L
    have hU : (⋃ i, U i) = A ∪ L := by
      apply Subset.antisymm
      · apply iUnion_subset
        intro i
        by_cases hi : i = 0 <;> simp [U, hi]
      · exact union_subset (by simpa [U] using subset_iUnion U 0)
          (by simpa [U] using subset_iUnion U 1)
    rw [← hU]
    exact formatCover_iUnion fun i => by by_cases hi : i = 0 <;> simp [U, hi, hA, hL]
  have heq : μ (A ∪ L) = μ L :=
    le_antisymm (hmax _ hc) (measure_mono subset_union_right)
  have hdiff : (A ∪ L) \ L = A \ L := by ext x; simp
  rw [← hdiff, measure_sdiff subset_union_right (formatCover_measurable hm hL).nullMeasurableSet
    (measure_ne_top μ L), heq, tsub_self]

/-- The maximal layers may be selected nested. Their maximal masses are
    intrinsic, and every smaller admissible set misses the new layer a.e. -/
theorem format_nested_layers (μ : Measure X) [IsFiniteMeasure μ]
    (P : ℕ → Set X → Prop)
    (hm : ∀ r A, P r A → MeasurableSet A) (he : ∀ r, P r ∅)
    (hmono : ∀ r t, r ≤ t → ∀ A, P r A → P t A) :
    ∃ L : ℕ → Set X, Monotone L ∧
      (∀ r, FormatCountableCover (P r) (L r)) ∧
      (∀ r A, FormatCountableCover (P r) A → μ (A \ L r) = 0) ∧
      (∀ r A, FormatCountableCover (P r) A → μ A ≤ μ (L r)) := by
  choose M hM hmass hnull using fun r => format_maximal_layer μ (hm r) (he r)
  let L (r : ℕ) := ⋃ t : ℕ, if t ≤ r then M t else ∅
  have hsub (r : ℕ) : M r ⊆ L r := by
    simpa [L] using subset_iUnion (fun t : ℕ => if t ≤ r then M t else ∅) r
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    apply iUnion_mono
    intro j
    by_cases hj : j ≤ r
    · simp [hj, hj.trans hrt]
    · simp [hj]
  · intro r
    apply formatCover_iUnion
    intro t
    by_cases ht : t ≤ r
    · simpa [ht] using formatCover_mono (hmono t r ht) (hM t)
    · simpa [ht] using (show FormatCountableCover (P r) ∅ from
        ⟨fun _ => ∅, fun _ => he r, by simp⟩)
  · intro r A hA
    apply measure_mono_null (t := A \ M r) _ (hnull r A hA)
    exact sdiff_subset_sdiff_right (hsub r)
  · intro r A hA
    exact (hmass r A hA).trans (measure_mono (hsub r))

/-- Priority pieces can be measurable without being definable. Every subset of
    the old dimension class has zero mass under the restricted new layer. -/
theorem format_priority_piece_null (μ : Measure X) {L D T : Set X}
    (hm : MeasurableSet D) (hT : T ⊆ Lᶜ) (hD : μ (D \ L) = 0) :
    μ.restrict T D = 0 := by
  rw [Measure.restrict_apply hm]
  apply measure_mono_null (t := D \ L) _ hD
  intro x hx
  exact ⟨hx.1, hT hx.2⟩

#print axioms Network.format_maximal_layer
#print axioms Network.format_nested_layers
#print axioms Network.format_priority_piece_null

end Network
