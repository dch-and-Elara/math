import OddWheelPhysicalLabelInverse
import OddWheelExactChildEndpointModels

/-! Fully reversible typed contracted-child matching adapter: the physical
parent labels remain the fibres of the smaller wheel or the K4 edge map. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section
variable {r t : ℕ} {U : Finset (Node r)}

local instance (S : Finset (Node r)) (e : Edge r) : Decidable (crossing S e) :=
  Classical.propDecidable _

def physicalImage (S : Finset (PhysicalLabel U)) : Finset (Edge r) := S.image Subtype.val

theorem lift_physical_image (S : Finset (PhysicalLabel U)) : liftedChildEdges (physicalImage S)=S := by
  classical
  ext a
  simp only [liftedChildEdges,physicalImage,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨b,hb,he⟩
    exact (Subtype.ext he : b=a) ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem physical_image_touches (S : Finset (PhysicalLabel U)) (e : Edge r)
    (h : e∈physicalImage S) : touches U e := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact a.property

theorem physical_image_degree (M : @ChildEndpointModel r t U) (S : Finset (PhysicalLabel U))
    (hP : projectedPerfect M.edge S) (v : Node r) (hv : v∈U) :
    degree (physicalImage S) v=1 := by
  classical
  unfold degree physicalImage
  rw [Finset.sum_image (fun _ _ _ _ he=>Subtype.ext he)]
  simp_rw [← child_projection_incident_at_retained M _ v hv]
  exact hP (M.vertex v)

theorem physical_image_singleton_cross (M : @ChildEndpointModel r t U) (S : Finset (PhysicalLabel U))
    (hP : projectedPerfect M.edge S) : ∃ e,restrictCrosses (physicalImage S) U={e} := by
  classical
  apply Finset.card_eq_one.mp
  have h : (((restrictCrosses (physicalImage S) U).card:ℕ):ℝ)=1 := by
    calc
      _ = ∑ e ∈ restrictCrosses (physicalImage S) U,(1:ℝ) := by simp
      _ = ∑ e ∈ physicalImage S,if crossing U e then (1:ℝ) else 0 := by
        rw [restrictCrosses,Finset.sum_filter]
      _ = ∑ a ∈ S,if crossing U a.val then (1:ℝ) else 0 := by
        unfold physicalImage
        rw [Finset.sum_image (fun _ _ _ _ he=>Subtype.ext he)]
      _ = projectedDegree M.edge S M.ghost := by
        unfold projectedDegree
        simp_rw [child_projection_incident_at_ghost M]
      _ = 1 := hP M.ghost
  exact_mod_cast h

def projectedToActualChild (M : @ChildEndpointModel r t U)
    (S : {S : Finset (PhysicalLabel U) // projectedPerfect M.edge S}) : CutSide U :=
  ⟨physicalImage S.val,Classical.choose (physical_image_singleton_cross M S.val S.property),
    physical_image_touches S.val,physical_image_degree M S.val S.property,
    Classical.choose_spec (physical_image_singleton_cross M S.val S.property)⟩

def actualChildProjectedEquiv (M : @ChildEndpointModel r t U) :
    CutSide U ≃ {S : Finset (PhysicalLabel U) // projectedPerfect M.edge S} where
  toFun P := ⟨liftedChildEdges P.edges,actual_child_label_projection_is_perfect M P⟩
  invFun S := projectedToActualChild M S
  right_inv S := Subtype.ext (lift_physical_image S.val)
  left_inv P := by
    have he : physicalImage (liftedChildEdges P.edges : Finset (PhysicalLabel U))=P.edges :=
      lifted_child_image P.edges P.touches_side
    apply CutSide.eq_fields he
    have h₁ := (projectedToActualChild M
      ⟨liftedChildEdges P.edges,actual_child_label_projection_is_perfect M P⟩).exactly_one_contracted_edge
    change restrictCrosses (physicalImage (liftedChildEdges P.edges : Finset (PhysicalLabel U))) U=
      {(projectedToActualChild M ⟨liftedChildEdges P.edges,actual_child_label_projection_is_perfect M P⟩).label}
      at h₁
    rw [he,P.exactly_one_contracted_edge,Finset.singleton_inj] at h₁
    exact h₁.symm

def actualChildTypedMatchingEquiv (M : @ChildEndpointModel r t U) (ht : 1≤t) :
    CutSide U ≃ ActualLabelChoice M.edge :=
  (actualChildProjectedEquiv M).trans (actual_physical_label_choice_equiv ht M.edge).symm

def exact_outer_child_labelled (q : ℕ) (hq : 1≤q) :
    CutSide (other (shore (parent1 q))) ≃ ActualLabelChoice (exteriorEndpointModel hq).edge :=
  actualChildTypedMatchingEquiv (exteriorEndpointModel hq) hq

def exact_inner_child_labelled (q : ℕ) :
    CutSide (shore (parent1 q)) ≃ ActualLabelChoice (interiorEndpointModel q).edge :=
  actualChildTypedMatchingEquiv (interiorEndpointModel q) (by decide)

#print axioms physical_image_singleton_cross
#print axioms actualChildTypedMatchingEquiv
#print axioms exact_outer_child_labelled
#print axioms exact_inner_child_labelled
end
end MFS.OddWheelLabelled
