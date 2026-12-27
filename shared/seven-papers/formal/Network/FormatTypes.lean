import Network.FormatLayers
import Network.FormatFull
import Network.FormatMetadata

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

def formatPriorityPiece (C : ℕ → Set X) (k : ℕ) : Set X :=
  C k \ ⋃ j < k, C j

noncomputable def formatPriorityTag (C : ℕ → Set X) (x : X) : Option ℕ := by
  classical
  exact if h : ∃ k, x ∈ C k then some (Nat.find h) else none

omit [MeasurableSpace X] in
theorem formatPriorityTag_some (C : ℕ → Set X) (k : ℕ) :
    formatPriorityTag C ⁻¹' {some k} = formatPriorityPiece C k := by
  classical
  ext x
  change formatPriorityTag C x = some k ↔ x ∈ formatPriorityPiece C k
  unfold formatPriorityTag
  by_cases hx : ∃ k, x ∈ C k
  · rw [dite_eq_left hx]
    simp only [Option.some.injEq, formatPriorityPiece, mem_sdiff, mem_iUnion, not_exists]
    exact ⟨fun h => h ▸ ⟨Nat.find_spec hx, fun j hj => Nat.find_min hx hj⟩,
      fun h => le_antisymm (Nat.find_min' hx h.1) (le_of_not_gt fun hlt => h.2 _ hlt (Nat.find_spec hx))⟩
  · rw [dite_eq_right hx]
    exact iff_of_false (by simp) (fun h => hx ⟨k,h.1⟩)

omit [MeasurableSpace X] in
theorem formatPriorityTag_none (C : ℕ → Set X) :
    formatPriorityTag C ⁻¹' {none} = (⋃ j, C j)ᶜ := by
  classical
  ext x
  change formatPriorityTag C x = none ↔ x ∉ ⋃ j, C j
  unfold formatPriorityTag
  simp only [mem_iUnion]
  split_ifs <;> simp_all

theorem formatPriorityTag_measurable (C : ℕ → Set X) (hm : ∀ j, MeasurableSet (C j)) :
    @Measurable X (Option ℕ) _ ⊤ (formatPriorityTag C) := by
  let : MeasurableSpace (Option ℕ) := ⊤
  have : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩
  apply measurable_to_countable'
  intro o
  cases o with
  | none => rw [formatPriorityTag_none]; exact (MeasurableSet.iUnion hm).compl
  | some k =>
    rw [formatPriorityTag_some, formatPriorityPiece]
    exact (hm k).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ : j < k => hm j)

/-- Remove an earlier layer and give every point the first chart that
    contains it. Chart geometry is kept separate from this Borel tag. -/
theorem format_layer_chart_law {Y : Type*} [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (toChart : X → Y) (hm : Measurable toChart)
    {L C T : Set X} (hT : MeasurableSet T)
    (hTC : T ⊆ C) (hTL : T ⊆ Lᶜ) (Small : Set Y → Prop)
    (hNull : ∀ A, MeasurableSet A → Small A → μ ((C ∩ toChart ⁻¹' A) \ L) = 0) :
    ∀ A, MeasurableSet A → Small A → ((μ[|T]).map toChart) A = 0 := by
  intro A hA hs
  rw [Measure.map_apply hm hA, cond_apply hT]
  have hz : μ (T ∩ toChart ⁻¹' A) = 0 := by
    apply measure_mono_null _ (hNull A hA hs)
    intro x hx
    exact ⟨⟨hTC hx.1,hx.2⟩,hTL hx.1⟩
  simp [hz]

/-- Conditioning a finite independent family on its selected chart mask
    and then evaluating the chart variables gives precisely the product
    of its individually conditioned chart laws. -/
theorem format_chart_mask_product {n : ℕ} {Y : Fin n → Type*}
    [∀ i, MeasurableSpace (Y i)] (μ : (i : Fin n) → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (C : Fin n → Set X)
    (hm : ∀ i, MeasurableSet (C i)) (hp : ∀ i, μ i (C i) ≠ 0)
    (chart : (i : Fin n) → X → Y i) (hc : ∀ i, Measurable (chart i)) :
    ((Measure.pi μ)[|univ.pi C]).map (fun x i => chart i (x i)) =
      Measure.pi (fun i => ((μ i)[|C i]).map (chart i)) := by
  have he := format_conditional_product μ C hm hp
  have hp' (i : Fin n) : IsProbabilityMeasure ((μ i)[|C i]) := cond_isProbabilityMeasure (hp i)
  have hcond : (Measure.pi μ)[|univ.pi C] = Measure.pi (fun i => (μ i)[|C i]) := by
    rw [he, ProbabilityTheory.cond, Measure.pi_pi]
    rw [ENNReal.prod_inv_distrib]
    exact fun i _ _ _ _ => Or.inl (hp i)
  rw [hcond]
  exact Measure.pi_map_pi (fun i => (hc i).aemeasurable)

#print axioms Network.formatPriorityTag_measurable
#print axioms Network.format_layer_chart_law
#print axioms Network.format_chart_mask_product

end Network
