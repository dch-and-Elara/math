import Common.Represent
import Blocks.Components
import Forests.Incidence
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Sigma

namespace Journal.Forests.Representation

open Journal.Blocks Module BigOperators LabelledGraph

local instance : Fintype Vertex :=
  Fintype.ofList vertices (fun v => by cases v <;> simp [vertices])

local instance : Fintype EdgeType :=
  Fintype.ofList edgeTypes (fun e => by cases e <;> simp [edgeTypes])

private def typeVector (e : EdgeType) : Vertex → ℚ :=
  edgeVector e.ends.1 e.ends.2

private abbrev representatives (s : Support) := {i : Fin 3 // leaderKeep s i = true}

private def reference (s : Support) : LabelledGraph Vertex (Fin 3) :=
  ⟨fun i => (forestPrivate i, s.leader (forestPrivate i))⟩

private theorem private_injective :
    ∀ i j : Fin 3, forestPrivate i = forestPrivate j → i = j := by decide

private theorem reference_forest (s : Support) : (reference s).Forest (fun i => leaderKeep s i = true) := by
  apply forest_iff_cuts.mpr
  intro i hi
  have hne : s.leader (forestPrivate i) ≠ forestPrivate i := of_decide_eq_true hi
  refine ⟨(· = forestPrivate i), rfl, hne, ?_⟩
  intro j _ hji
  have h1 : forestPrivate j ≠ forestPrivate i := fun he => hji (private_injective j i he)
  have h2 : s.leader (forestPrivate j) ≠ forestPrivate i := by
    intro h
    apply hne
    rw [← h, Support.leader_idem]
  exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

private theorem representative_count (s : Support) :
    Fintype.card (representatives s) = s.rank := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem reference_rank (s : Support) :
    finrank ℚ (Submodule.span ℚ (Set.range (fun i : representatives s =>
      edgeVector (forestPrivate i.val) (s.leader (forestPrivate i.val))))) = s.rank := by
  rw [← representative_count s]
  have hi : LinearIndependent ℚ (fun i : representatives s => incidence (reference s) i.val) :=
    forest_linearIndependent (G := reference s) (s := fun i => leaderKeep s i = true)
      (reference_forest s)
  exact finrank_span_eq_card hi

private theorem lead_vector_mem (s : Support) (u : Vertex) :
    edgeVector u (s.leader u) ∈ Submodule.span ℚ (Set.range (fun i : representatives s =>
      edgeVector (forestPrivate i.val) (s.leader (forestPrivate i.val)))) := by
  by_cases hu : s.leader u = u
  · simp [hu, edgeVector]
  · have hu4 : u ≠ .v4 := fun h => hu (h ▸ s.leader_root)
    have hex : ∃ i : Fin 3, forestPrivate i = u := by
      cases u
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact (hu4 rfl).elim
    obtain ⟨i, rfl⟩ := hex
    exact Submodule.subset_span ⟨⟨i, decide_eq_true hu⟩, rfl⟩

private def supportAdj (s : Support) (u v : Vertex) : Prop :=
  ∃ e : EdgeType, s.has e = true ∧ ((u,v) = e.ends ∨ (v,u) = e.ends)

private theorem step_reach {s : Support} {u v : Vertex} (h : s.step u v = true) :
    Reach (supportAdj s) u v := by
  simp only [Support.step, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain rfl := of_decide_eq_true h
    exact .refl
  · obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
    obtain ⟨hs, hv⟩ := Bool.and_eq_true_iff.mp he
    exact Reach.edge ⟨e, hs, of_decide_eq_true hv⟩

private theorem connected_reach {s : Support} {u v : Vertex} (h : s.connected u v = true) :
    Reach (supportAdj s) u v := by
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  obtain ⟨hux, hrest⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hrest
  obtain ⟨hxy, hyv⟩ := Bool.and_eq_true_iff.mp hy
  exact (step_reach hux).trans ((step_reach hxy).trans (step_reach hyv))

private theorem connected_leader (s : Support) (v : Vertex) :
    s.connected v (s.leader v) = true := by
  revert v
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    intro v <;> cases v <;> decide

/-- Incidence columns of any subfamily with the specified occupied types have
the component rank of that support. Parallel occurrences can share a column. -/
theorem columnRank_of_support {E : Type*} (q : E → EdgeType) (X : Finset E)
    (s : Support) (hs : ∀ e, s.has e = true ↔ ∃ x ∈ X, q x = e) :
    columnRank (fun x => typeVector (q x)) X = s.rank := by
  rw [columnRank, ← reference_rank s]
  apply congrArg (fun P : Submodule ℚ (Vertex → ℚ) => finrank ℚ P)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let e := q x.val
    have he : s.has e = true := (hs e).mpr ⟨x.val, x.property, rfl⟩
    have hlead := s.leader_edge e he
    have h1 := lead_vector_mem s e.ends.1
    have h2 := lead_vector_mem s e.ends.2
    rw [hlead] at h1
    have hadd := Submodule.add_mem _ h1 (Submodule.neg_mem _ h2)
    rw [← edgeVector_reverse, edgeVector_trans] at hadd
    exact hadd
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply edgeVector_mem_of_reach _ _ (connected_reach (connected_leader s (forestPrivate i.val)))
    intro u v
    rintro ⟨e, he, huv | hvu⟩
    · obtain ⟨x, hx, rfl⟩ := (hs e).mp he
      have hv := Submodule.subset_span (R := ℚ) (s := Set.range (fun i : X => typeVector (q i.val)))
        ⟨⟨x, hx⟩, rfl⟩
      simpa [typeVector, ← huv] using hv
    · obtain ⟨x, hx, rfl⟩ := (hs e).mp he
      have hv := Submodule.subset_span (R := ℚ) (s := Set.range (fun i : X => typeVector (q i.val)))
        ⟨⟨x, hx⟩, rfl⟩
      rw [edgeVector_reverse v u]
      exact Submodule.neg_mem _ (by simpa [typeVector, ← hvu] using hv)

def selectionCounts {k : Nat} (X : Finset (Label k)) : Counts :=
  fun e => (X.filter (fun x => x.1 = e)).card

def graphicColumn {k : Nat} (x : Label k) : Vertex → ℚ :=
  typeVector x.1

private def matchingType : Matching → EdgeType
  | .j1 => .e34
  | .j2 => .e24
  | .j3 => .e14

def matchingColumn {k : Nat} (x : Label k) : Vertex → ℚ :=
  typeVector (matchingType x.1.matching)

private theorem typeVector_ne_zero (e : EdgeType) : typeVector e ≠ 0 := by
  intro h
  have hne : ∀ e : EdgeType, e.ends.1 ≠ e.ends.2 := by intro e; cases e <;> decide
  have hz := congrFun h e.ends.1
  simp [typeVector, edgeVector, vertexVector, hne e] at hz

theorem graphicColumn_ne_zero {k : Nat} (x : Label k) : graphicColumn x ≠ 0 :=
  typeVector_ne_zero x.1

theorem matchingColumn_ne_zero {k : Nat} (x : Label k) : matchingColumn x ≠ 0 :=
  typeVector_ne_zero (matchingType x.1.matching)

private theorem count_pos {k : Nat} (X : Finset (Label k)) (e : EdgeType) :
    0 < selectionCounts X e ↔ ∃ x ∈ X, x.1 = e := by
  rw [selectionCounts, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter]

theorem graphic_column_rank {k : Nat} (X : Finset (Label k)) :
    columnRank graphicColumn X = gRank (selectionCounts X) := by
  apply columnRank_of_support (fun x => x.1) X (Support.ofCounts (selectionCounts X))
  intro e
  simp only [Support.has_ofCounts, decide_eq_true_eq, count_pos]

theorem matching_column_rank {k : Nat} (X : Finset (Label k)) :
    columnRank matchingColumn X = hRank (selectionCounts X) := by
  rw [hRank_eq_rank]
  apply columnRank_of_support (fun x => matchingType x.1.matching) X (hSupport (selectionCounts X))
  intro e
  cases e <;>
    simp only [hSupport, Support.has, Bool.false_eq_true, decide_eq_true_eq,
      matchingSize, Nat.add_pos_iff_pos_or_pos, count_pos]
  all_goals
    constructor
    · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩) <;> exact ⟨x, hx, by simp [he, EdgeType.matching, matchingType]⟩
    · rintro ⟨⟨e, i⟩, hx, he⟩
      cases e <;> simp_all [EdgeType.matching, matchingType] <;>
        first | exact Or.inl ⟨i, hx⟩ | exact Or.inr ⟨i, hx⟩

#print axioms graphic_column_rank
#print axioms matching_column_rank

end Journal.Forests.Representation
