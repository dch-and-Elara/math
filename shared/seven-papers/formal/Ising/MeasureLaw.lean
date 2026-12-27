import Ising.Projection
import Mathlib.Probability.ProductMeasure

namespace Ising

open Finset MeasureTheory
open scoped BigOperators ENNReal

lemma Law.ext_mass {X : Type*} [Fintype X] {p q : Law X} (h : ∀ x, p.mass x = q.mass x) :
    p = q := by
  cases p
  cases q
  congr
  exact funext h

namespace Law

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The finite probability table of a measure on a finite discrete space. -/
noncomputable def ofMeasure (μ : Measure X) [IsProbabilityMeasure μ] : Law X where
  mass x := (μ {x}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), sum_measure_singleton]
    simp

theorem ofMeasure_map [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    let _ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    (ofMeasure (μ.map f)) = (ofMeasure μ).push f := by
  classical
  let _ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  apply ext_mass
  intro y
  change ((μ.map f) {y}).toReal = ∑ i, if f i = y then (μ {i}).toReal else 0
  have he : f ⁻¹' {y} = ↑((univ : Finset X).filter fun x ↦ f x = y) := by ext; simp
  rw [Measure.map_apply hf (measurableSet_singleton _), he, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), sum_filter]

end Law

section Product

variable {I V : Type*} [Fintype V]

theorem measurable_coord_restrict (e : V ↪ I) :
    Measurable (fun (s : Config I) (v : V) ↦ s (e v)) :=
  Measurable.of_eval fun v ↦ measurable_pi_apply (e v)

/-- Finite coordinate projections of the actual infinite product are the
product of the chosen coordinate masses, even for a noninitial subset. -/
theorem infinitePi_coords_mass (p : I → Measure Bool) [∀ i, IsProbabilityMeasure (p i)]
    (e : V ↪ I) (a : Config V) :
    (Measure.infinitePi p).map (fun (s : Config I) (v : V) ↦ s (e v)) {a} =
      ∏ v, p (e v) {a v} := by
  classical
  let S : Finset I := univ.map e
  let t (i : I) : Set Bool := {x | ∀ v, e v = i → x = a v}
  have he : (fun (s : Config I) (v : V) ↦ s (e v)) ⁻¹' {a} = Set.pi ↑S t := by
    ext s
    change (fun v ↦ s (e v)) = a ↔ ∀ i ∈ (S : Set I), s i ∈ t i
    constructor
    · intro h i _ v hv
      exact hv ▸ congrFun h v
    · intro h
      funext v
      exact h (e v) (mem_map_of_mem e (mem_univ v)) v rfl
  rw [Measure.map_apply (measurable_coord_restrict e) (measurableSet_singleton a), he,
    Measure.infinitePi_pi p (fun i _ ↦ trivial)]
  unfold S
  rw [prod_map]
  apply prod_congr rfl
  intro v _
  congr 1
  ext x
  exact ⟨fun h ↦ h v rfl, fun h u hu ↦ by simpa [e.injective hu] using h⟩

end Product
end Ising
