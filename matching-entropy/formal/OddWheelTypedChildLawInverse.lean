import OddWheelTypedChildLabelReadout
import OddWheelPhysicalEdgeFibreMax

/-! Onto transport on actual child probability laws and fixed physical
label marginals. No assumption that the child fibre maximum equals a
different network representation's entropy. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted MFS.OddWheelCutLabelEntropy
open Finset Set
open scoped BigOperators
noncomputable section
variable {r t : ℕ} {U : Finset (Node r)}

def returnChildLaw (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (Q : LabelLaw (FibreLabels M.edge)) (P : CutSide U) : ℝ :=
  Q.weight ((actualChildTypedMatchingEquiv M ht P).m) ((actualChildTypedMatchingEquiv M ht P).z)

theorem typed_law_roundtrip_weight (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (Q : LabelLaw (FibreLabels M.edge)) :
    readChildWeight M ht (returnChildLaw M ht Q)=Q.weight := by
  classical
  funext m z
  by_cases h : realizes m z
  · rw [readChildWeight,dif_pos h,returnChildLaw,Equiv.apply_symm_apply]
  · rw [readChildWeight,dif_neg h,Q.support m z h]

theorem returned_child_total (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (Q : LabelLaw (FibreLabels M.edge)) : (∑ A,returnChildLaw M ht Q A)=1 := by
  have h := child_weight_sum M ht (returnChildLaw M ht Q) id rfl
  rw [typed_law_roundtrip_weight M ht Q] at h
  exact h.symm.trans Q.total

def recoveredTypedLaw (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (Q : LabelLaw (FibreLabels M.edge)) : LabelLaw (FibreLabels M.edge) :=
  transportChildLaw M ht (returnChildLaw M ht Q) (fun A=>Q.nonneg ((actualChildTypedMatchingEquiv M ht) A).m ((actualChildTypedMatchingEquiv M ht) A).z) (returned_child_total M ht Q)

theorem typed_law_roundtrip (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (Q : LabelLaw (FibreLabels M.edge)) : recoveredTypedLaw M ht Q=Q := by
  have hw : (recoveredTypedLaw M ht Q).weight=Q.weight := typed_law_roundtrip_weight M ht Q
  generalize hr : recoveredTypedLaw M ht Q=R at hw ⊢
  cases R
  cases Q
  cases hw
  rfl

theorem return_child_in_physical_fibre (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (p : CutSide U→ℝ) (hn : ∀ A,0≤p A) (hT : ∑ A,p A=1)
    (Q : LabelLaw (FibreLabels M.edge))
    (h : sameLabelMarginals (transportChildLaw M ht p hn hT) Q) :
    returnChildLaw M ht Q∈sideFibre p := by
  classical
  refine side_fibre_mem.mpr ⟨fun A=>Q.nonneg _ _,returned_child_total M ht Q,fun e=>?_⟩
  by_cases hE : touches U e
  · let b : PhysicalLabel U := ⟨e,hE⟩
    let a : FibreLabels M.edge (M.edge b) := ⟨b,rfl⟩
    have hQ := actual_child_label_marginal M ht (returnChildLaw M ht Q)
      (fun A=>Q.nonneg ((actualChildTypedMatchingEquiv M ht) A).m ((actualChildTypedMatchingEquiv M ht) A).z) (returned_child_total M ht Q) (M.edge b) a
    change labelMass (recoveredTypedLaw M ht Q) (M.edge b) a=
      childEdgeMass (returnChildLaw M ht Q) e at hQ
    rw [typed_law_roundtrip] at hQ
    have hP := actual_child_label_marginal M ht p hn hT (M.edge b) a
    exact hQ.symm.trans ((h _ a).trans hP)
  · rw [child_edge_zero_if_absent _ e hE,child_edge_zero_if_absent _ e hE]

theorem typed_child_fibre_max_transports (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (p₀ p : CutSide U→ℝ) (hp : p∈sideFibre p₀) (hMax : IsMaxOn ent (sideFibre p₀) p) :
    IsGreatest {H : ℝ | ∃ Q : LabelLaw (FibreLabels M.edge),
      sameLabelMarginals (transportChildLaw M ht p (side_fibre_mem.mp hp).1
        (side_fibre_mem.mp hp).2.1) Q ∧ labelEntropy Q=H} (ent p) := by
  let P := transportChildLaw M ht p (side_fibre_mem.mp hp).1 (side_fibre_mem.mp hp).2.1
  have hpE : labelEntropy P=ent p := child_entropy_transport M ht p _ _
  refine ⟨⟨P,fun _ _=>rfl,hpE⟩,?_⟩
  rintro H ⟨Q,hQ,rfl⟩
  have hR := return_child_in_physical_fibre M ht p _ _ Q hQ
  have hT : returnChildLaw M ht Q∈sideFibre p₀ := by
    obtain ⟨hn,hTot,hM⟩ := side_fibre_mem.mp hR
    exact side_fibre_mem.mpr ⟨hn,hTot,fun e=>(hM e).trans ((side_fibre_mem.mp hp).2.2 e)⟩
  have he : labelEntropy Q=ent (returnChildLaw M ht Q) := by
    have h := child_entropy_transport M ht (returnChildLaw M ht Q) (fun A=>Q.nonneg ((actualChildTypedMatchingEquiv M ht) A).m ((actualChildTypedMatchingEquiv M ht) A).z)
      (returned_child_total M ht Q)
    change labelEntropy (recoveredTypedLaw M ht Q)=_ at h
    rwa [typed_law_roundtrip] at h
  rw [he]
  exact hMax hT

#print axioms typed_law_roundtrip_weight
#print axioms typed_law_roundtrip
#print axioms return_child_in_physical_fibre
#print axioms typed_child_fibre_max_transports
end
end MFS.OddWheelLabelled
