import OddWheelPhysicalLabelAdapter
import OddWheelCutCoordinatesOriginal

/-! Actual contraction-to-label-class input. The physical child retains
original edge labels. A vertex quotient and endpoint-preserving projection
transport its genuine perfect matching, not any arbitrary matching set. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section

abbrev PhysicalLabel {r : ℕ} (U : Finset (Node r)) := {e : Edge r // touches U e}

instance {r : ℕ} (U : Finset (Node r)) : Fintype (PhysicalLabel U) := Fintype.ofFinite _

structure ChildEndpointModel {r t : ℕ} (U : Finset (Node r)) where
  vertex : Node r→Node t
  ghost : Node t
  ghost_iff : ∀ v,vertex v=ghost ↔ v∉U
  retained_inj : Set.InjOn vertex (U : Set (Node r))
  vertex_onto : Function.Surjective vertex
  edge : PhysicalLabel U→Edge t
  incident_exact : ∀ a v,incident (edge a) v ↔ vertex (source a.val)=v∨vertex (target a.val)=v

theorem child_projection_incident_at_retained {r t : ℕ} {U : Finset (Node r)}
    (M : @ChildEndpointModel r t U) (a : PhysicalLabel U) (v : Node r) (hv : v∈U) :
    incident (M.edge a) (M.vertex v)↔incident a.val v := by
  rw [M.incident_exact]
  have hneq : M.vertex v≠M.ghost := fun h=>(M.ghost_iff v).mp h hv
  constructor
  · rintro (h|h)
    · have hs : source a.val∈U := by
        by_contra hn
        exact hneq (h.symm.trans ((M.ghost_iff (source a.val)).mpr hn))
      exact Or.inl (M.retained_inj hs hv h)
    · have hs : target a.val∈U := by
        by_contra hn
        exact hneq (h.symm.trans ((M.ghost_iff (target a.val)).mpr hn))
      exact Or.inr (M.retained_inj hs hv h)
  · rintro (h|h)
    · exact Or.inl (congrArg M.vertex h)
    · exact Or.inr (congrArg M.vertex h)

theorem child_projection_incident_at_ghost {r t : ℕ} {U : Finset (Node r)}
    (M : @ChildEndpointModel r t U) (a : PhysicalLabel U) :
    incident (M.edge a) M.ghost↔crossing U a.val := by
  rw [M.incident_exact,M.ghost_iff,M.ghost_iff]
  have hh := a.property
  unfold touches at hh
  unfold crossing
  tauto

def liftedChildEdges {r : ℕ} {U : Finset (Node r)} (S : Finset (Edge r)) : Finset (PhysicalLabel U) := by
  classical
  exact Finset.univ.filter (fun a=>a.val∈S)

theorem lifted_child_image {r : ℕ} {U : Finset (Node r)} (S : Finset (Edge r))
    (h : ∀ e∈S,touches U e) : ((liftedChildEdges S : Finset (PhysicalLabel U)).image Subtype.val)=S := by
  classical
  ext e
  simp only [liftedChildEdges,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro he
    exact ⟨⟨e,h e he⟩,he,rfl⟩

theorem lifted_child_sum {r : ℕ} {U : Finset (Node r)} (S : Finset (Edge r))
    (h : ∀ e∈S,touches U e) (f : Edge r→ℝ) :
    (∑ a ∈ (liftedChildEdges S : Finset (PhysicalLabel U)),f a.val)=∑ e ∈ S,f e := by
  classical
  calc
    _ = ∑ e ∈ ((liftedChildEdges S : Finset (PhysicalLabel U)).image Subtype.val),f e :=
      (Finset.sum_image (fun _ _ _ _ he=>Subtype.ext he)).symm
    _ = _ := by rw [lifted_child_image S h]

theorem actual_child_label_projection_is_perfect {r t : ℕ} {U : Finset (Node r)}
    (M : @ChildEndpointModel r t U) (P : CutSide U) :
    projectedPerfect M.edge (liftedChildEdges P.edges) := by
  classical
  intro v
  by_cases hv : v=M.ghost
  · subst v
    calc
      _ = ∑ a ∈ (liftedChildEdges P.edges : Finset (PhysicalLabel U)),
          (if crossing U a.val then (1:ℝ) else 0) := by
        unfold projectedDegree
        apply Finset.sum_congr rfl
        intro a _
        simp [child_projection_incident_at_ghost M a]
      _ = ∑ e ∈ P.edges,if crossing U e then (1:ℝ) else 0 :=
        lifted_child_sum P.edges P.touches_side (fun e=>if crossing U e then (1:ℝ) else 0)
      _ = ∑ _e ∈ restrictCrosses P.edges U,(1:ℝ) := by rw [restrictCrosses,Finset.sum_filter]
      _ = 1 := by simp [P.exactly_one_contracted_edge]
  · obtain ⟨u,hu⟩ := M.vertex_onto v
    have hU : u∈U := by
      by_contra hn
      exact hv (hu.symm.trans ((M.ghost_iff u).mpr hn))
    rw [← hu]
    calc
      _ = ∑ a ∈ (liftedChildEdges P.edges : Finset (PhysicalLabel U)),
          (if incident a.val u then (1:ℝ) else 0) := by
        unfold projectedDegree
        apply Finset.sum_congr rfl
        intro a _
        simp [child_projection_incident_at_retained M a u hU]
      _ = ∑ e ∈ P.edges,if incident e u then (1:ℝ) else 0 :=
        lifted_child_sum P.edges P.touches_side (fun e=>if incident e u then (1:ℝ) else 0)
      _ = 1 := P.original_degree_one u hU

theorem actual_child_projection_has_matching {r t : ℕ} {U : Finset (Node r)}
    (M : @ChildEndpointModel r t U) (ht : 1≤t) (P : CutSide U) :
    ∃! m : Matching t,actualChosenEdges m=((liftedChildEdges P.edges : Finset (PhysicalLabel U)).image M.edge) :=
  labelled_set_projects_to_actual_matching ht M.edge _ (actual_child_label_projection_is_perfect M P)

#print axioms child_projection_incident_at_retained
#print axioms child_projection_incident_at_ghost
#print axioms actual_child_label_projection_is_perfect
#print axioms actual_child_projection_has_matching
end
end MFS.OddWheelLabelled
