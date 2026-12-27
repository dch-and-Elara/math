import Network.LanguagePieces

namespace Network.Language
open Set MeasureTheory
noncomputable section

variable {s : ℕ} {d : Fin s → ℕ}

/-- Finite descriptions are enumerated by a countable type. A description
includes the actual topology, widths, and all branch and metadata ports. -/
structure ExecutionTrace (d : Fin s → ℕ) where
  n : ℕ
  topology : Topology s n
  width : Fin n → ℕ
  ports : FormatTameTrace topology d width

def ExecutionTrace.linear (t : ExecutionTrace d) : Prop :=
  ∃ l : Linear t.topology d t.width, Exact t.topology univ (fun v => l v)

variable {ι : Type} [Countable ι] (tr : ι → ExecutionTrace d)
  (μ : (i : Fin s) → Measure (Block (d i))) [∀ i, IsProbabilityMeasure (μ i)]
  (exec : Source d → Option ι) (Win : Set (Source d))

/-- The chosen trace must actually run on a positive part of the original
success event. Neither the success event nor the branch classifier needs
to be measurable. Only the separately encoded source maps need be Borel. -/
theorem selected_trace
    (terminate : ∀ᵐ x ∂Measure.pi μ, x ∈ Win → ∃ t, exec x = some t)
    (correct : ∀ x ∈ Win, ∀ t, exec x = some t →
      x ∈ (tr t).ports.exactSet (tr t).topology)
    (small : ∀ t i A, (tr t).ports.projection.rawSmall i A → μ i A = 0)
    (positive : Measure.pi μ Win ≠ 0) :
    ∃ t, Measure.pi μ {x ∈ Win | exec x = some t} ≠ 0 ∧ (tr t).linear := by
  have ht : ∃ t, Measure.pi μ {x ∈ Win | exec x = some t} ≠ 0 := by
    by_contra! h
    apply positive
    refine measure_mono_null (t := {x | ¬(x ∈ Win → ∃ t, exec x = some t)} ∪
      ⋃ t, {x ∈ Win | exec x = some t}) ?_ (measure_union_null terminate (measure_iUnion_null h))
    intro x hx
    by_cases e : ∃ t, exec x = some t
    · obtain ⟨t,he⟩ := e
      exact Or.inr (mem_iUnion.mpr ⟨t,hx,he⟩)
    exact Or.inl (fun h => e (h hx))
  obtain ⟨t,h⟩ := ht
  refine ⟨t,h,?_⟩
  let T := (tr t).ports
  apply format_tame_positive_borel (tr t).topology T.layout T.downstream
    T.geometry T.projection μ T.encode T.measurable (small t)
  exact fun hz => h (measure_mono_null (fun x hx => correct x hx.1 t hx.2) hz)

theorem budget_impossibility
    (terminate : ∀ᵐ x ∂Measure.pi μ, x ∈ Win → ∃ t, exec x = some t)
    (correct : ∀ x ∈ Win, ∀ t, exec x = some t →
      x ∈ (tr t).ports.exactSet (tr t).topology)
    (small : ∀ t i A, (tr t).ports.projection.rawSmall i A → μ i A = 0)
    (budget : ∀ t, ¬ (tr t).linear) : Measure.pi μ Win = 0 := by
  by_contra h
  obtain ⟨t,_,l⟩ := selected_trace tr μ exec Win terminate correct small h
  exact budget t l

end
#print axioms selected_trace
#print axioms budget_impossibility
end Network.Language
