import OddWheelTypedChildLawInverse
import OddWheelOriginalCutDeficit
import Mathlib.Logic.Equiv.Sum

/-! Apply the independently signed original L9 to actual contracted children
only after the typed laws, physical label marginals, exact fibre maxima, and
the literal root complement are transported. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelRooted MFS.OddWheelCurvature
open MFS.OddWheelCutLabelEntropy
open Finset Set
open scoped BigOperators
noncomputable section
variable {r t : ℕ} {U : Finset (Node r)}

local instance {r : ℕ} (e : Edge r) (v : Node r) : Decidable (incident e v) :=
  Classical.propDecidable _
local instance {r : ℕ} (S : Finset (Node r)) (e : Edge r) : Decidable (crossing S e) :=
  Classical.propDecidable _

theorem sum_physical_label_fibres (M : @ChildEndpointModel r t U) (g : PhysicalLabel U→ℝ) :
    (∑ e,∑ a : FibreLabels M.edge e,g a.val)=∑ a : PhysicalLabel U,g a := by
  classical
  rw [← Fintype.sum_sigma']
  exact (Equiv.sigmaFiberEquiv M.edge).sum_comp g

theorem sum_physical_labels_with_zero_elsewhere (g : Edge r→ℝ)
    (hg : ∀ e,¬touches U e→g e=0) : (∑ a : PhysicalLabel U,g a.val)=∑ e,g e := by
  classical
  calc
    _ = ∑ e ∈ Finset.univ.filter (touches U),g e :=
      (Finset.sum_subtype _ (by simp) g).symm
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (fun e _ he=>hg e (by simpa using he))

theorem child_F_eq_typed (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (hn : ∀ A,0≤p A) (hT : ∑ A,p A=1) :
    labelF (transportChildLaw M ht p hn hT)=∑ e,f (childEdgeMass p e) := by
  classical
  unfold labelF
  calc
    _ = ∑ e,∑ a : FibreLabels M.edge e,f (childEdgeMass p a.val.val) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg f (actual_child_label_marginal M ht p hn hT e a)
    _ = ∑ a : PhysicalLabel U,f (childEdgeMass p a.val) :=
      sum_physical_label_fibres M (fun a=>f (childEdgeMass p a.val))
    _ = _ := by
      exact sum_physical_labels_with_zero_elsewhere (U:=U) (fun e=>f (childEdgeMass p e))
        (fun e h=>by
          change f (childEdgeMass p e)=0
          rw [child_edge_zero_if_absent p e h]
          simp [f])

theorem child_W_eq_typed (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (hn : ∀ A,0≤p A) (hT : ∑ A,p A=1) (v : Node t)
    (star : Edge r→Prop) [DecidablePred star]
    (hStar : ∀ a : PhysicalLabel U,incident (M.edge a) v↔star a.val) :
    labelW (transportChildLaw M ht p hn hT) v=
      ∑ e,if star e then 0 else b (childEdgeMass p e) := by
  classical
  unfold labelW
  calc
    _ = ∑ e,∑ a : FibreLabels M.edge e,
      if incident e v then 0 else b (childEdgeMass p a.val.val) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : incident e v
        · simp only [if_pos h,Finset.sum_const_zero]
        · simp only [if_neg h]
          apply Finset.sum_congr rfl
          intro a _
          exact congrArg b (actual_child_label_marginal M ht p hn hT e a)
    _ = ∑ e,∑ a : FibreLabels M.edge e,
      if star a.val.val then 0 else b (childEdgeMass p a.val.val) := by
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro a _
        have h : incident e v↔star a.val.val := by simpa only [a.property] using hStar a.val
        simp only [h]
    _ = ∑ a : PhysicalLabel U,if star a.val then 0 else b (childEdgeMass p a.val) :=
      sum_physical_label_fibres M (fun a=>if star a.val then 0 else b (childEdgeMass p a.val))
    _ = _ := by
      exact sum_physical_labels_with_zero_elsewhere (U:=U)
        (fun e=>if star e then 0 else b (childEdgeMass p e))
        (fun e h=>by
          change (if star e then 0 else b (childEdgeMass p e))=0
          rw [child_edge_zero_if_absent p e h,complement_zero]
          split <;> rfl)

theorem original_L9_on_actual_typed_child (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (p₀ p : CutSide U→ℝ) (hp : p∈sideFibre p₀) (hMax : IsMaxOn ent (sideFibre p₀) p)
    (v : Node t) (star : Edge r→Prop) [DecidablePred star]
    (hStar : ∀ a : PhysicalLabel U,incident (M.edge a) v↔star a.val) :
    (∑ e,f (childEdgeMass p e))-ent p≤K0*(∑ e,if star e then 0 else b (childEdgeMass p e)) := by
  let P := transportChildLaw M ht p (side_fibre_mem.mp hp).1 (side_fibre_mem.mp hp).2.1
  obtain ⟨H,hH,hBound⟩ := original_L9_labelled ht P
  have hMax' := typed_child_fibre_max_transports M ht p₀ p hp hMax
  have he : H=ent p := hH.unique hMax'
  have h := hBound v
  rw [he] at h
  simpa only [P,child_F_eq_typed M ht p,child_W_eq_typed M ht p _ _ v star hStar] using h

theorem original_smaller_child_root_bound {q : ℕ} (hq : 1≤q)
    (p₀ p : CutSide (other (shore (parent1 q)))→ℝ) (hp : p∈sideFibre p₀)
    (hMax : IsMaxOn ent (sideFibre p₀) p) :
    (∑ e,f (childEdgeMass p e))-ent p≤
      K0*(∑ e,if incident e none then 0 else b (childEdgeMass p e)) := by
  have h (a : PhysicalLabel (other (shore (parent1 q)))) :
      incident ((exteriorEndpointModel hq).edge a) none↔incident a.val none :=
    child_projection_incident_at_retained (exteriorEndpointModel hq) a none
      (other_mem.mpr (hub_not_mem_shore (parent1 q)))
  exact original_L9_on_actual_typed_child (exteriorEndpointModel hq) hq p₀ p hp hMax none
    (fun e=>incident e none) h

theorem original_four_vertex_child_root_bound {q : ℕ}
    (p₀ p : CutSide (shore (parent1 q))→ℝ) (hp : p∈sideFibre p₀)
    (hMax : IsMaxOn ent (sideFibre p₀) p) :
    (∑ e,f (childEdgeMass p e))-ent p≤
      K0*(∑ e,if crossing (shore (parent1 q)) e then 0 else b (childEdgeMass p e)) :=
  original_L9_on_actual_typed_child (interiorEndpointModel q) (by decide) p₀ p hp hMax none
    (crossing (shore (parent1 q))) (child_projection_incident_at_ghost (interiorEndpointModel q))

theorem original_normalized_L34_boundary_from_typed_children {q : ℕ} (hq : 1≤q)
    (P : Law (q+1)) (hZ : spoke P (parent1 q)=0) : D P≤K0*W P none := by
  obtain ⟨Q,hQ,_,hL,hR,hD,hW⟩ :=
    original_actual_tight_deficit_and_root (show 2≤q+1 by omega) (parent1 q) P hZ
  obtain ⟨hpL,hpR⟩ := same_parent_to_same_sides (lawToPhysicalCut (show 2≤q+1 by omega) (parent1 q) P hZ) Q hQ
  have h₁ := original_four_vertex_child_root_bound _ _ hpL hL
  have h₂ := original_smaller_child_root_bound hq _ _ hpR hR
  rw [hD,hW]
  simpa only [mul_add] using add_le_add h₁ h₂

theorem original_L34_boundary_from_typed_children {r : ℕ} (hr : 2≤r)
    (P : Law r) (i : Vertex r) (hZ : spoke P i=0) : D P≤K0*W P none := by
  cases r with
  | zero => omega
  | succ q =>
    let s := i-parent1 q
    have hs : rotate s (parent1 q)=i := by
      change parent1 q+(i-parent1 q)=i
      abel
    obtain ⟨Q,hQ,hR⟩ := rotate_actual_law P s
    have hz := hQ (parent1 q)
    rw [hs,hZ] at hz
    obtain ⟨hD,hW⟩ := rotate_hub_invariant P Q s hR
    rw [← hD,← hW]
    exact original_normalized_L34_boundary_from_typed_children (by omega) Q hz

#print axioms child_F_eq_typed
#print axioms child_W_eq_typed
#print axioms original_L9_on_actual_typed_child
#print axioms original_smaller_child_root_bound
#print axioms original_four_vertex_child_root_bound
#print axioms original_L34_boundary_from_typed_children
end
end MFS.OddWheelLabelled
