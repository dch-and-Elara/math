import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Width

/-- Coordinate cutoffs in a countable discrete label product give tightness.
    The state coordinate may live in an arbitrary compact Hausdorff space. -/
theorem tight_of_coordinate_cutoffs {L X J : Type*} [TopologicalSpace L] [DiscreteTopology L]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Encodable J]
    [MeasurableSpace (J → L × X)] [BorelSpace (J → L × X)]
    (F : Set (ProbabilityMeasure (J → L × X)))
    (h : ∀ j : J, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set L, K.Finite ∧
        ∀ μ ∈ F, (μ : Measure (J → L × X)) {x | (x j).1 ∉ K} ≤ ε) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (J → L × X)) : Measure (J → L × X)) | μ ∈ F} := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let b : J → ℝ≥0∞ := fun j => (ε / 2) * (2⁻¹ : ℝ≥0∞)^Encodable.encode j
  have hb : ∀ j, 0 < b j := by
    intro j
    have he : 0 < ε / (2 : ℝ≥0∞) := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    exact ENNReal.mul_pos he.ne'
      (pow_ne_zero _ (by norm_num))
  choose K hK htail using fun j => h j (b j) (hb j)
  let C : Set (J → L × X) := Set.pi Set.univ (fun j => K j ×ˢ Set.univ)
  have hc : IsCompact C := isCompact_univ_pi (fun j => (hK j).isCompact.prod isCompact_univ)
  refine ⟨C,hc,?_⟩
  rintro μ ⟨ν,hν,rfl⟩
  have heq : Cᶜ = ⋃ j, {x : J → L × X | (x j).1 ∉ K j} := by
    ext x
    simp [C]
  rw [heq]
  calc
    _ ≤ ∑' j, (ν : Measure (J → L × X)) {x | (x j).1 ∉ K j} := measure_iUnion_le _
    _ ≤ ∑' j, b j := tsum_le_tsum (fun j => htail j ν hν)
    _ ≤ ε := by
      simp only [b, ENNReal.tsum_mul_left]
      calc
        _ ≤ (ε / 2) * 2 := by gcongr; exact ENNReal.tsum_geometric_two_encode_le_two
        _ = ε := ENNReal.div_mul_cancel (by norm_num) (by norm_num)

theorem compact_closure_of_coordinate_cutoffs {L X J : Type*}
    [TopologicalSpace L] [DiscreteTopology L] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Encodable J] [MeasurableSpace (J → L × X)] [BorelSpace (J → L × X)]
    (F : Set (ProbabilityMeasure (J → L × X)))
    (h : ∀ j : J, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set L, K.Finite ∧
        ∀ μ ∈ F, (μ : Measure (J → L × X)) {x | (x j).1 ∉ K} ≤ ε) :
    IsCompact (closure F) :=
  isCompact_closure_of_isTightMeasureSet (tight_of_coordinate_cutoffs F h)

end Width

