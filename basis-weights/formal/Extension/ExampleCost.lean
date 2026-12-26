import Extension.GraphicCost
import Mathlib.Data.ZMod.Basic

/-! A four-cycle with a more expensive diagonal and weights in `ZMod 4`. -/

open Set

namespace SS3.ExampleCost

/-- Edges `0` through `3` follow the cycle. Edge `4` is the diagonal from `0` to `2`. -/
def tail : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]

def head : Fin 5 → Fin 4 := ![1, 2, 3, 0, 2]

def cost (e : Fin 5) : ℤ := if e = 4 then 2 else 1

def weight (diagonal : ZMod 4) (e : Fin 5) : ZMod 4 := if e = 4 then diagonal else e.val

/-- Delete the indicated edge from the four-cycle. -/
def omittedTree (i : Fin 4) : Finset (Fin 5) := ({0, 1, 2, 3} : Finset (Fin 5)).erase i.castSucc

theorem omittedTree_card (i : Fin 4) : (omittedTree i).card = 3 := by
  fin_cases i <;> decide

private theorem connected_of_path {S : Set (Fin 5)} {u v w z : Fin 4}
    (huv : (incidenceSetoid tail head S).r u v) (hvw : (incidenceSetoid tail head S).r v w)
    (hwz : (incidenceSetoid tail head S).r w z) (hcover : ∀ x, x = u ∨ x = v ∨ x = w ∨ x = z) :
    IncidenceConnected tail head S := by
  let r := (incidenceSetoid tail head S).iseqv
  have hroot (x : Fin 4) : (incidenceSetoid tail head S).r u x := by
    rcases hcover x with rfl | rfl | rfl | rfl
    · exact r.refl _
    · exact huv
    · exact r.trans huv hvw
    · exact r.trans (r.trans huv hvw) hwz
  exact fun x y => r.trans (r.symm (hroot x)) (hroot y)

theorem omittedTree_connected (i : Fin 4) : IncidenceConnected tail head (omittedTree i : Set (Fin 5)) := by
  fin_cases i
  · exact connected_of_path (incidence_endpoints_related tail head (e := 1) (by decide))
      (incidence_endpoints_related tail head (e := 2) (by decide))
      (incidence_endpoints_related tail head (e := 3) (by decide)) (by decide)
  · exact connected_of_path (incidence_endpoints_related tail head (e := 2) (by decide))
      (incidence_endpoints_related tail head (e := 3) (by decide))
      (incidence_endpoints_related tail head (e := 0) (by decide)) (by decide)
  · exact connected_of_path (incidence_endpoints_related tail head (e := 3) (by decide))
      (incidence_endpoints_related tail head (e := 0) (by decide))
      (incidence_endpoints_related tail head (e := 1) (by decide)) (by decide)
  · exact connected_of_path (incidence_endpoints_related tail head (e := 0) (by decide))
      (incidence_endpoints_related tail head (e := 1) (by decide))
      (incidence_endpoints_related tail head (e := 2) (by decide)) (by decide)

theorem full_connected : IncidenceConnected tail head univ :=
  (omittedTree_connected 0).mono (subset_univ _)

theorem omittedTree_cost (i : Fin 4) : (∑ e ∈ omittedTree i, cost e) = 3 := by
  fin_cases i <;> decide

theorem spanningTree_cost_lower_bound {T : Finset (Fin 5)} (hT : IsSpanningTree tail head T) :
    3 ≤ ∑ e ∈ T, cost e := by
  have hcard : T.card = 3 := by simpa [Nat.card_eq_fintype_card] using hT.1
  calc
    (3 : ℤ) = ∑ _ ∈ T, (1 : ℤ) := by simp [hcard]
    _ ≤ ∑ e ∈ T, cost e := Finset.sum_le_sum fun e _ => by by_cases he : e = 4 <;> simp [cost, he]

theorem omittedTree_minCost (i : Fin 4) : IsMinCostSpanningTree tail head cost (omittedTree i) := by
  refine ⟨⟨?_, omittedTree_connected i⟩, fun T hT => ?_⟩
  · simpa [Nat.card_eq_fintype_card] using omittedTree_card i
  · rw [omittedTree_cost]
    exact spanningTree_cost_lower_bound hT

theorem omittedTree_weight (diagonal : ZMod 4) (i : Fin 4) :
    (∑ e ∈ omittedTree i, weight diagonal e) = 2 - (i.val : ZMod 4) := by
  have hweight : ∀ e ∈ omittedTree i, weight diagonal e = (e.val : ZMod 4) := by
    intro e he
    have h4 : e ≠ 4 := by
      rintro rfl
      exact (by decide : (4 : Fin 5) ∉ ({0, 1, 2, 3} : Finset (Fin 5))) (Finset.mem_of_mem_erase he)
    simp [weight, h4]
  rw [Finset.sum_congr rfl hweight]
  fin_cases i <;> decide

/-- Every target is realized by a globally minimum-cost spanning tree, for any diagonal weight. -/
theorem every_target (diagonal s : ZMod 4) :
    ∃ T : Finset (Fin 5), IsMinCostSpanningTree tail head cost T ∧
      (∑ e ∈ T, weight diagonal e) = s := by
  have htable (i : Fin 4) := omittedTree_weight diagonal i
  fin_cases s
  · exact ⟨omittedTree 2, omittedTree_minCost 2, (htable 2).trans (by change _ = (0 : ZMod 4); decide)⟩
  · exact ⟨omittedTree 1, omittedTree_minCost 1, (htable 1).trans (by change _ = (1 : ZMod 4); decide)⟩
  · exact ⟨omittedTree 0, omittedTree_minCost 0, (htable 0).trans (by change _ = (2 : ZMod 4); decide)⟩
  · exact ⟨omittedTree 3, omittedTree_minCost 3, (htable 3).trans (by change _ = (3 : ZMod 4); decide)⟩

theorem treeSums_eq_univ (diagonal : ZMod 4) :
    minCostTreeSums tail head cost (fun e => {weight diagonal e}) = univ := by
  apply eq_univ_of_forall
  intro s
  obtain ⟨T, hT, hsum⟩ := every_target diagonal s
  exact ⟨T, hT, weight diagonal, fun _ _ => rfl, hsum⟩

end SS3.ExampleCost
