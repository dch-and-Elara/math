import Common.RepresentCoordinates
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Journal.Forests.Representation

open Module BigOperators

variable {E V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Exactly `d` rational rows suffice to represent the elongated rank on every
subset of labels. The original vector is retained as the first projection. -/
theorem exists_add_rows [Fintype E] (v : E → V) (d : Nat) :
    ∃ rows : E → Fin d → ℚ, ∀ s : Finset E,
      columnRank (fun e => (v e, rows e)) s = min s.card (columnRank v s + d) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun s => ?_⟩
    have h := columnRank_map v s (LinearMap.inl ℚ V (Fin 0 → ℚ))
      (fun _ _ he => congrArg Prod.fst he)
    change columnRank (fun e => (v e, (0 : Fin 0 → ℚ))) s = columnRank v s at h
    simpa [Nat.min_eq_right (columnRank_le v s)] using h
  | succ d ih =>
    obtain ⟨earlier, hearlier⟩ := ih
    obtain ⟨row, hrow⟩ := exists_add_row (fun e => (v e, earlier e))
    refine ⟨fun e => prepend (row e) (earlier e), fun s => ?_⟩
    refine (columnRank_regroup v earlier row s).trans ((hrow s).trans ?_)
    rw [hearlier s]
    omega

theorem linearIndepOn_iff_columnRank (v : E → V) (s : Finset E) :
    LinearIndepOn ℚ v (s : Set E) ↔ columnRank v s = s.card := by
  change LinearIndependent ℚ (fun e : s => v e) ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, columnRank]
  exact eq_comm

theorem independent_iff_nullity_le (v : E → V) (d : Nat) (rows : E → Fin d → ℚ)
    (h : ∀ s : Finset E,
      columnRank (fun e => (v e, rows e)) s = min s.card (columnRank v s + d))
    (s : Finset E) :
    LinearIndepOn ℚ (fun e => (v e, rows e)) (s : Set E) ↔ s.card - columnRank v s ≤ d := by
  rw [linearIndepOn_iff_columnRank, h]
  omega

private theorem columnRank_pos_of_member (v : E → V) (s : Finset E) {e : E}
    (he : e ∈ s) (hne : v e ≠ 0) : 1 ≤ columnRank v s := by
  rw [columnRank]
  let S := Submodule.span ℚ (Set.range fun j : s => v j)
  let : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  change 1 ≤ finrank ℚ S
  apply Submodule.one_le_finrank_iff.mpr
  intro hz
  have hm : v e ∈ S := Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
  exact hne (by simpa [hz] using hm)

/-- A positive elongation of a loopless represented matroid is simple:
every subset with at most two labels is independent in the new representation. -/
theorem simple_of_rank_formula (v : E → V) (hloopless : ∀ e, v e ≠ 0)
    {d : Nat} (hd : 1 ≤ d) (rows : E → Fin d → ℚ)
    (hr : ∀ s : Finset E,
      columnRank (fun e => (v e, rows e)) s = min s.card (columnRank v s + d))
    (s : Finset E) (hs : s.card ≤ 2) :
    LinearIndepOn ℚ (fun e => (v e, rows e)) (s : Set E) := by
  apply (independent_iff_nullity_le v d rows hr s).mpr
  by_cases hz : s.Nonempty
  · obtain ⟨e, he⟩ := hz
    have hp := columnRank_pos_of_member v s he (hloopless e)
    omega
  · have he : s.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hz)
    omega

theorem exists_add_rows_simple [Fintype E] (v : E → V) (hloopless : ∀ e, v e ≠ 0)
    {d : Nat} (hd : 1 ≤ d) :
    ∃ rows : E → Fin d → ℚ,
      (∀ s : Finset E,
        columnRank (fun e => (v e, rows e)) s = min s.card (columnRank v s + d)) ∧
      (∀ s : Finset E, s.card ≤ 2 → LinearIndepOn ℚ (fun e => (v e, rows e)) (s : Set E)) := by
  obtain ⟨rows, hr⟩ := exists_add_rows v d
  exact ⟨rows, hr, simple_of_rank_formula v hloopless hd rows hr⟩

#print axioms exists_add_rows
#print axioms independent_iff_nullity_le
#print axioms exists_add_rows_simple

end Journal.Forests.Representation
