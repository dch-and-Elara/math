import OddWheelTypedChildLawTransport

/-! Exact physical edge marginal readback through typed child-law transport.
The physical label is not confused with its collapsed endpoint class. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section
variable {r t : ℕ} {U : Finset (Node r)}

theorem projected_child_actual_readout (M : @ChildEndpointModel r t U) (ht : 1≤t) (P : CutSide U) :
    readActualLabels M.edge ((actualChildTypedMatchingEquiv M ht P).z)=liftedChildEdges P.edges := by
  let E := actual_physical_label_choice_equiv ht M.edge
  exact congrArg Subtype.val (E.apply_symm_apply (actualChildProjectedEquiv M P))

theorem child_typed_choice_event (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (P : CutSide U) (e : Edge t) (a : FibreLabels M.edge e) :
    (actualChildTypedMatchingEquiv M ht P).z e=some a ↔ a.val.val∈P.edges := by
  classical
  let z := (actualChildTypedMatchingEquiv M ht P).z
  have he : a.val∈readActualLabels M.edge z↔a.val.val∈P.edges := by
    change a.val∈readActualLabels M.edge ((actualChildTypedMatchingEquiv M ht P).z)↔_
    rw [projected_child_actual_readout]
    simp [liftedChildEdges]
  rw [← he]
  simp only [readActualLabels,Finset.mem_filter,Finset.mem_univ,true_and,a.property]
  change z e=some a↔flattenedChoice z e=some a.val
  cases h : z e with
  | none => simp [flattenedChoice,h]
  | some j => simp [flattenedChoice,h,Subtype.ext_iff]

theorem actual_child_label_marginal (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (hn : ∀ A,0≤p A) (hT : ∑ A,p A=1) (e : Edge t) (a : FibreLabels M.edge e) :
    labelMass (transportChildLaw M ht p hn hT) e a=
      ∑ A,if a.val.val∈A.edges then p A else 0 := by
  classical
  let w := fun A : CutSide U=>if a.val.val∈A.edges then p A else 0
  have hpt (m : Matching t) (z : Choices (FibreLabels M.edge)) :
      (if z e=some a then readChildWeight M ht p m z else 0)=readChildWeight M ht w m z := by
    by_cases h : realizes m z
    · let A := (actualChildTypedMatchingEquiv M ht).symm ⟨m,z,h⟩
      have he : z e=some a↔a.val.val∈A.edges := by
        have hh := child_typed_choice_event M ht A e a
        rw [show (actualChildTypedMatchingEquiv M ht) A=⟨m,z,h⟩ from
          Equiv.apply_symm_apply _ _] at hh
        exact hh
      simp only [readChildWeight,dif_pos h]
      change (if z e=some a then p A else 0)=if a.val.val∈A.edges then p A else 0
      simp only [he]
    · simp [readChildWeight,h]
  unfold labelMass rawLabelMass
  simp only [transportChildLaw]
  simp_rw [hpt]
  exact child_weight_sum M ht w id rfl

#print axioms child_typed_choice_event
#print axioms actual_child_label_marginal
end
end MFS.OddWheelLabelled
