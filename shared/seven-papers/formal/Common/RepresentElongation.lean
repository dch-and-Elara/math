import Common.RepresentBlocks
import Common.RepresentSum
import Elongation.Stars

namespace Journal.Forests.Representation

open Journal.Blocks Seven.Elongation BigOperators

variable {k t : Nat}

noncomputable def selected (s : Ground k t → Prop) : Finset (Ground k t) :=
  open scoped Classical in Finset.univ.filter s

@[simp] theorem mem_selected {s : Ground k t → Prop} {e : Ground k t} :
    e ∈ selected s ↔ s e := by
  classical
  simp [selected]

theorem selected_card (s : Ground k t → Prop) : (selected s).card = mass s := by
  classical
  simp only [selected, mass, Finset.card_filter]

theorem selectionCounts_count (s : Ground k t → Prop) (i : Fin t) :
    selectionCounts (slice (selected s) i) = count s i := by
  classical
  funext e
  rw [selectionCounts, count, ← Finset.card_filter]
  symm
  apply Finset.card_bij (fun j _ => (⟨e, j⟩ : Label k))
  · intro j hj
    simpa only [Finset.mem_filter, mem_slice, mem_selected, Finset.mem_univ, true_and, and_true]
      using hj
  · intro a _ b _ h
    exact Fin.ext (congrArg (fun x : Label k => x.2.val) h)
  · rintro ⟨f, j⟩ hj
    obtain ⟨hm, hfe⟩ := Finset.mem_filter.mp hj
    change f = e at hfe
    subst f
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_selected.mp (mem_slice.mp hm)⟩, rfl⟩

def graphicSum (k t : Nat) (e : Ground k t) : Fin t → Vertex → ℚ :=
  sumColumn (fun _ => graphicColumn) e

def matchingSum (k t : Nat) (e : Ground k t) : Fin t → Vertex → ℚ :=
  sumColumn (fun _ => matchingColumn) e

theorem graphic_global_rank (s : Ground k t → Prop) :
    columnRank (graphicSum k t) (selected s) = sumFin (fun i => gRank (count s i)) := by
  change columnRank (sumColumn (fun _ : Fin t => graphicColumn)) (selected s) = _
  rw [columnRank_directSum, sumFin_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [graphic_column_rank, selectionCounts_count]

theorem matching_global_rank (s : Ground k t → Prop) :
    columnRank (matchingSum k t) (selected s) = sumFin (fun i => hRank (count s i)) := by
  change columnRank (sumColumn (fun _ : Fin t => matchingColumn)) (selected s) = _
  rw [columnRank_directSum, sumFin_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [matching_column_rank, selectionCounts_count]

theorem graphic_global_nullity (s : Ground k t → Prop) :
    (selected s).card - columnRank (graphicSum k t) (selected s) =
      sumFin (fun i => gNullity (count s i)) := by
  rw [selected_card, graphic_global_rank, mass_eq]
  simp only [sumFin_eq, gNullity]
  exact (Finset.sum_tsub_distrib _ (fun i _ => gRank_le_size (count s i))).symm

theorem matching_global_nullity (s : Ground k t → Prop) :
    (selected s).card - columnRank (matchingSum k t) (selected s) =
      sumFin (fun i => hNullity (count s i)) := by
  rw [selected_card, matching_global_rank, mass_eq]
  simp only [sumFin_eq, hNullity]
  exact (Finset.sum_tsub_distrib _ (fun i _ => hRank_le_size (count s i))).symm

/-- A representation of the budget model used in the integer and fractional proofs. -/
def RepresentsBudget (v : Ground k t → Fin t → Vertex → ℚ) (ν : Counts → Nat) (d : Nat) : Prop :=
  ∃ rows : Ground k t → Fin d → ℚ,
    (∀ X : Finset (Ground k t),
      columnRank (fun e => (v e, rows e)) X = min X.card (columnRank v X + d)) ∧
    (∀ s : Ground k t → Prop,
      LinearIndepOn ℚ (fun e => (v e, rows e)) {e | s e} ↔
        sumFin (fun i => ν (count s i)) ≤ d) ∧
    (1 ≤ d → ∀ X : Finset (Ground k t), X.card ≤ 2 →
      LinearIndepOn ℚ (fun e => (v e, rows e)) (X : Set (Ground k t)))

private theorem representsBudget_of_nullity (v : Ground k t → Fin t → Vertex → ℚ)
    (ν : Counts → Nat) (d : Nat) (hloopless : ∀ e, v e ≠ 0)
    (hν : ∀ s : Ground k t → Prop,
      (selected s).card - columnRank v (selected s) = sumFin (fun i => ν (count s i))) :
    RepresentsBudget v ν d := by
  obtain ⟨rows, hr⟩ := exists_add_rows v d
  refine ⟨rows, hr, fun s => ?_, fun hd => simple_of_rank_formula v hloopless hd rows hr⟩
  have hset : (selected s : Set (Ground k t)) = {e | s e} := by ext e; exact mem_selected
  rw [← hset, independent_iff_nullity_le v d rows hr, hν]

theorem graphic_elongation_representation (k t d : Nat) :
    RepresentsBudget (graphicSum k t) gNullity d :=
  representsBudget_of_nullity _ _ d
    (sumColumn_ne_zero _ (fun _ => graphicColumn_ne_zero)) graphic_global_nullity

theorem matching_elongation_representation (k t d : Nat) :
    RepresentsBudget (matchingSum k t) hNullity d :=
  representsBudget_of_nullity _ _ d
    (sumColumn_ne_zero _ (fun _ => matchingColumn_ne_zero)) matching_global_nullity

#print axioms selectionCounts_count
#print axioms graphic_global_rank
#print axioms matching_global_rank
#print axioms graphic_global_nullity
#print axioms matching_global_nullity
#print axioms graphic_elongation_representation
#print axioms matching_elongation_representation

end Journal.Forests.Representation
