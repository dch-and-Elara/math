import Generic.Tight

namespace Width.Generic

open Filter Function MeasureTheory Set
open scoped Classical ENNReal

abbrev Path (L X : Type) := ℤ → L × X

variable {L X : Type}

def shift (t : ℤ) (z : Path L X) : Path L X :=
  fun i => z (i + t)

theorem iterate_shift_one (j : ℕ) (z : Path L X) :
    (shift 1)^[j] z = shift (j : ℤ) z := by
  induction j with
  | zero =>
    funext i
    simp [shift]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp [shift, add_assoc, add_comm (1 : ℤ) (j : ℤ)]

variable [Countable L] [TopologicalSpace L] [DiscreteTopology L] [TopologicalSpace X]
  [MeasurableSpace (Path L X)] [BorelSpace (Path L X)]

/-- All integer coordinates admit a finite label cutoff simultaneously,
uniformly in the empirical prefix length for each prescribed error. -/
theorem ae_coordinate_prefix_tight (μ : ProbabilityMeasure (Path L X))
    (hshift : MeasurePreserving (shift 1) (μ : Measure (Path L X)) μ) :
    ∀ᵐ z ∂(μ : Measure (Path L X)), ∀ t : ℤ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set L, K.Finite ∧ ∀ n : ℕ,
        frequency (fun j : ℕ => (z (t + (j : ℤ))).1) Kᶜ n ≤ ε := by
  apply ae_all_iff.mpr
  intro t
  let q := fun z : Path L X => (z t).1
  have hc : Continuous q := continuous_fst.comp (continuous_apply t)
  have hq (K : Set L) : MeasurableSet (q ⁻¹' K) :=
    ((isOpen_discrete K).preimage hc).measurableSet
  simpa only [q, iterate_shift_one, shift] using ae_prefix_tight hshift q hq

/-- The starting-point lemma in 3163 §2, with a lower bound valid in every
nonempty prefix. Only the unit shift is used in the proof. -/
theorem exists_generic_point_all_prefix (μ : ProbabilityMeasure (Path L X))
    (hshift : MeasurePreserving (shift 1) (μ : Measure (Path L X)) μ)
    (E : Set (Path L X)) (hE : MeasurableSet E) (hpos : (μ : Measure (Path L X)) E ≠ 0)
    (h : Path L X → Prop) (hh : ∀ᵐ z ∂(μ : Measure (Path L X)), h z) :
    ∃ z ∈ E, h z ∧
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ n : ℕ,
        c ≤ frequency (fun j : ℕ => shift (j : ℤ) z) E n) ∧
      ∀ t : ℤ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set L, K.Finite ∧ ∀ n : ℕ,
        frequency (fun j : ℕ => (z (t + (j : ℤ))).1) Kᶜ n ≤ ε := by
  obtain ⟨z, hz, ⟨hzH, hzT⟩, c, hc, hret⟩ :=
    exists_all_prefix_returns hshift hE hpos (hh.and (ae_coordinate_prefix_tight μ hshift))
  exact ⟨z, hz, hzH, ⟨c, hc, by simpa only [iterate_shift_one] using hret⟩, hzT⟩

/-- Requested interface, expressed directly using the two prefix counts. -/
theorem exists_generic_point (μ : ProbabilityMeasure (Path L X))
    (hshift : ∀ t : ℤ, MeasurePreserving (fun p j => p (j + t)) (μ : Measure (Path L X)) μ)
    (E : Set (Path L X)) (hE : MeasurableSet E) (hpos : (μ : Measure (Path L X)) E ≠ 0)
    (h : Path L X → Prop) (hh : ∀ᵐ z ∂(μ : Measure (Path L X)), h z) :
    ∃ z ∈ E, h z ∧
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c ≤ (↑(n + 1) : ℝ≥0∞)⁻¹ *
          ↑((Finset.range (n + 1)).filter
            (fun j : ℕ => (fun i : ℤ => z (i + (j : ℤ))) ∈ E)).card) ∧
      ∀ t : ℤ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set L, K.Finite ∧ ∀ n : ℕ,
        (↑(n + 1) : ℝ≥0∞)⁻¹ *
          ↑((Finset.range (n + 1)).filter (fun j : ℕ => (z (t + (j : ℤ))).1 ∉ K)).card ≤ ε := by
  obtain ⟨z, hz, hzH, ⟨c, hc, hret⟩, ht⟩ :=
    exists_generic_point_all_prefix μ (hshift 1) E hE hpos h hh
  refine ⟨z, hz, hzH, ⟨c, hc, Filter.Eventually.of_forall hret⟩, ?_⟩
  simpa only [frequency, Set.mem_compl_iff] using ht

#print axioms exists_generic_point_all_prefix
#print axioms exists_generic_point

end Width.Generic
