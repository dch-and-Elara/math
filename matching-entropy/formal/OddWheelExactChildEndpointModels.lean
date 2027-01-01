import OddWheelContractedChildTyped

/-! The two endpoint-model instances required by the original three-rim
cut. Actual labels are the original retained physical edges on each side.
This is a specific witness, not an assumed endpoint projection. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
noncomputable section

theorem center_shore_rim_membership {q : ℕ} (i : Vertex (q+1)) :
    some i∈shore (parent1 q) ↔ i.val≤2 := by
  rw [rim_mem_shore,pred_parent1,next_parent1]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact (show (0:ℕ)≤2 from by decide)
    · exact (show (1:ℕ)≤2 from by decide)
    · exact (show (2:ℕ)≤2 from by decide)
  · intro h
    have he : i.val=0∨i.val=1∨i.val=2 := by omega
    rcases he with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))

def exteriorRimClass {q : ℕ} : Edge (q+1)→Edge q
  | .inl i => .inl (outerRim i)
  | .inr i => .inr (outerRim i)

def exteriorEndpointModel {q : ℕ} (hq : 1≤q) :
    @ChildEndpointModel (q+1) q (other (shore (parent1 q))) where
  vertex := outerNode
  ghost := some (zero q)
  ghost_iff v := by
    cases v with
    | none => simp [outerNode,other_mem,hub_not_mem_shore]
    | some i =>
      simp only [outerNode,Option.some.injEq,other_mem,not_not,center_shore_rim_membership]
      exact outer_rim_merge i
  retained_inj := by
    intro u hu v hv he
    change u∈other (shore (parent1 q)) at hu
    change v∈other (shore (parent1 q)) at hv
    cases u with
    | none => cases v <;> simp_all [outerNode]
    | some i =>
      cases v with
      | none => simp [outerNode] at he
      | some j =>
        have h := (outside_only_identifies_three i j).mp (Option.some.inj he)
        rcases h with h|h
        · exact congrArg some h
        · exact False.elim ((other_mem.mp hu) ((center_shore_rim_membership i).mpr h.1))
  vertex_onto := by
    intro v
    cases v with
    | none => exact ⟨none,rfl⟩
    | some i => exact ⟨some (childRimLift i),congrArg some (outer_rim_lift i)⟩
  edge a := exteriorRimClass a.val
  incident_exact a v := by
    cases he : a.val with
    | inl i => rfl
    | inr i =>
      have h := a.property
      rw [he] at h
      obtain ⟨hS,hT⟩ := outer_rim_endpoints i ((outside_has_exact_rim_labels hq i).mp h)
      rw [incident]
      change (source (.inr (outerRim i))=v∨target (.inr (outerRim i))=v)↔_
      rw [← hS,← hT]

def interiorK4Class {q : ℕ} (a : PhysicalLabel (shore (parent1 q))) : Edge 1 :=
  Classical.choose (inside_edge_is_K4_class a.val a.property)

def interiorEndpointModel (q : ℕ) : @ChildEndpointModel (q+1) 1 (shore (parent1 q)) where
  vertex := insideNode
  ghost := none
  ghost_iff v := by
    constructor
    · intro h hv
      exact ((inside_node_retained v).mpr hv) h
    · intro h
      by_contra hn
      exact h ((inside_node_retained v).mp hn)
  retained_inj := fun _ hu _ hv h=>inside_injective_on_shore _ _ hu hv h
  vertex_onto := insideNode_surjective q
  edge := interiorK4Class
  incident_exact a v := by
    have he := (Classical.choose_spec (inside_edge_is_K4_class a.val a.property)).1
    change ((source (interiorK4Class a)=insideNode (source a.val) ∧
      target (interiorK4Class a)=insideNode (target a.val))∨
      (source (interiorK4Class a)=insideNode (target a.val) ∧
      target (interiorK4Class a)=insideNode (source a.val))) at he
    rcases he with ⟨hS,hT⟩|⟨hS,hT⟩
    · rw [incident,hS,hT]
    · rw [incident,hS,hT,or_comm]

theorem actual_outer_child_is_labelled_smaller {q : ℕ} (hq : 1≤q)
    (P : CutSide (other (shore (parent1 q)))) :
    ∃! m : Matching q,actualChosenEdges m=
      ((liftedChildEdges P.edges : Finset (PhysicalLabel (other (shore (parent1 q))))).image
        (exteriorEndpointModel hq).edge) :=
  actual_child_projection_has_matching (exteriorEndpointModel hq) hq P

theorem actual_inner_child_is_labelled_K4 {q : ℕ} (P : CutSide (shore (parent1 q))) :
    ∃! m : Matching 1,actualChosenEdges m=
      ((liftedChildEdges P.edges : Finset (PhysicalLabel (shore (parent1 q)))).image
        (interiorEndpointModel q).edge) :=
  actual_child_projection_has_matching (interiorEndpointModel q) (by decide) P

#print axioms exteriorEndpointModel
#print axioms interiorEndpointModel
#print axioms actual_outer_child_is_labelled_smaller
#print axioms actual_inner_child_is_labelled_K4
end
end MFS.OddWheelLabelled
