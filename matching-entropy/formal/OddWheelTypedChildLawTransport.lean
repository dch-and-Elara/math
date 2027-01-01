import OddWheelTypedChildMatchings
import OddWheelPhysicalCutLaws
import OddWheelActualLabelMax

/-! Typed child-law transport: a distribution on actual CutSide states is
transported to the corresponding uniquely labelled choices, without adding
invalid-state mass or altering entropy. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section
variable {r t : ℕ} {U : Finset (Node r)}

instance fibreLabelFintype (π : PhysicalLabel U→Edge t) (e : Edge t) :
    Fintype (FibreLabels π e) := Fintype.ofFinite _

def actualLabelChoiceSubtypeEquiv (π : PhysicalLabel U→Edge t) :
    ActualLabelChoice π ≃ {x : Matching t × Choices (FibreLabels π) // realizes x.1 x.2} where
  toFun x := ⟨(x.m,x.z),x.valid⟩
  invFun x := ⟨x.val.1,x.val.2,x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

def readChildWeight (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (m : Matching t) (z : Choices (FibreLabels M.edge)) : ℝ := by
  classical
  exact if h : realizes m z then p ((actualChildTypedMatchingEquiv M ht).symm ⟨m,z,h⟩) else 0

theorem child_weight_sum (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (f : ℝ→ℝ) (h0 : f 0=0) :
    (∑ m,∑ z,f (readChildWeight M ht p m z))=∑ A,f (p A) := by
  classical
  let D := fun x : Matching t × Choices (FibreLabels M.edge)=>realizes x.1 x.2
  let g := fun x : Matching t × Choices (FibreLabels M.edge)=>f (readChildWeight M ht p x.1 x.2)
  let E := (actualChildTypedMatchingEquiv M ht).trans (actualLabelChoiceSubtypeEquiv M.edge)
  have hN : (∑ x : {x // ¬D x},g x.val)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hn : ¬realizes x.val.1 x.val.2 := x.property
    simp [g,readChildWeight,hn,h0]
  have hsum := Fintype.sum_subtype_add_sum_subtype D g
  rw [hN,add_zero] at hsum
  calc
    _ = ∑ x : Matching t × Choices (FibreLabels M.edge),g x := (Fintype.sum_prod_type g).symm
    _ = ∑ x : {x // D x},g x.val := hsum.symm
    _ = ∑ A : CutSide U,g (E A).val := (E.sum_comp (fun x=>g x.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      let a := (actualChildTypedMatchingEquiv M ht) A
      change f (readChildWeight M ht p a.m a.z)=_
      rw [readChildWeight,dif_pos a.valid]
      change f (p ((actualChildTypedMatchingEquiv M ht).symm a))=f (p A)
      rw [show a=(actualChildTypedMatchingEquiv M ht) A from rfl,Equiv.symm_apply_apply]

def transportChildLaw (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (hn : ∀ A,0≤p A) (hT : ∑ A,p A=1) : LabelLaw (FibreLabels M.edge) where
  weight := readChildWeight M ht p
  nonneg m z := by
    unfold readChildWeight
    split
    · exact hn _
    · exact le_rfl
  total := (child_weight_sum M ht p id rfl).trans hT
  support m z h := by simp [readChildWeight,h]

theorem child_entropy_transport (M : @ChildEndpointModel r t U) (ht : 1≤t) (p : CutSide U→ℝ)
    (hn : ∀ A,0≤p A) (hT : ∑ A,p A=1) :
    labelEntropy (transportChildLaw M ht p hn hT)=∑ A,Real.negMulLog (p A) :=
  child_weight_sum M ht p Real.negMulLog Real.negMulLog_zero

#print axioms child_weight_sum
#print axioms transportChildLaw
#print axioms child_entropy_transport
end
end MFS.OddWheelLabelled
