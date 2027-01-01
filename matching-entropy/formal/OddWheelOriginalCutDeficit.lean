import OddWheelPhysicalZeroSpokeBridge
import OddWheelPhysicalEdgeFibreMax
import OddWheelActualLabelMax

/-! C339 L34 original simple odd-wheel cut: actual conditional child
maximizers on labelled contracted graphs recover the original parent
entropy maximum and both exact rooted accounting identities. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open MFS.OddWheelCutLabelEntropy
open Finset
open scoped BigOperators
noncomputable section

local instance {r : ℕ} (e : Edge r) (v : Node r) : Decidable (incident e v) :=
  Classical.propDecidable _
local instance {r : ℕ} (U : Finset (Node r)) (e : Edge r) : Decidable (crossing U e) :=
  Classical.propDecidable _

theorem physical_zero_spoke_mass_determines_parent_weight {r : ℕ} (hr : 2≤r) (i : Vertex r)
    (P : CutLaw (shore i)) (C : CutParent (shore i)) :
    parentEdgeMass P (.inl ((actualZeroSpokeEquiv hr i).symm C).val.partner)=P.w C := by
  classical
  let E := actualZeroSpokeEquiv hr i
  let j := (E.symm C).val.partner
  have hh (T : CutParent (shore i)) : (Sum.inl j : Edge r)∈T.edges ↔ T=C := by
    rw [physical_inverse_edges hr i T]
    simp only [actualChosenEdges,Finset.mem_filter,Finset.mem_univ,true_and,used,decide_eq_true_eq]
    constructor
    · intro h
      have hval : (E.symm T).val=(E.symm C).val := (matchingEquiv r).injective h
      exact E.symm.injective (Subtype.ext hval)
    · rintro rfl
      rfl
  change parentEdgeMass P (.inl j)=P.w C
  unfold parentEdgeMass
  simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem same_tight_physical_edges_determine_entropy {r : ℕ} (hr : 2≤r) (i : Vertex r)
    (P Q : CutLaw (shore i)) (h : sameParentEdges P Q) :
    physicalCutEntropy Q=physicalCutEntropy P := by
  unfold physicalCutEntropy
  apply Finset.sum_congr rfl
  intro C _
  exact congrArg Real.negMulLog
    ((physical_zero_spoke_mass_determines_parent_weight hr i Q C).symm.trans
      ((h _).trans (physical_zero_spoke_mass_determines_parent_weight hr i P C)))

theorem original_actual_tight_deficit_and_root {r : ℕ} (hr : 2≤r) (i : Vertex r)
    (P : Law r) (hZ : spoke P i=0) :
    ∃ Q : CutLaw (shore i),
      sameParentEdges (lawToPhysicalCut hr i P hZ) Q ∧
      physicalCutEntropy Q=spokeEntropy P ∧
      IsMaxOn ent (sideFibre (leftLaw (lawToPhysicalCut hr i P hZ))) (leftLaw Q) ∧
      IsMaxOn ent (sideFibre (rightLaw (lawToPhysicalCut hr i P hZ))) (rightLaw Q) ∧
      D P=((∑ e,f (childEdgeMass (leftLaw Q) e))-ent (leftLaw Q))+
        ((∑ e,f (childEdgeMass (rightLaw Q) e))-ent (rightLaw Q)) ∧
      W P none=(∑ e,if crossing (shore i) e then 0 else b (childEdgeMass (leftLaw Q) e))+
        ∑ e,if incident e none then 0 else b (childEdgeMass (rightLaw Q) e) := by
  let R := lawToPhysicalCut hr i P hZ
  obtain ⟨Q,hQ,_,hL,hR,hEnt⟩ := actual_physical_fibre_max R
  have he : physicalCutEntropy Q=spokeEntropy P :=
    (same_tight_physical_edges_determine_entropy hr i R Q hQ).trans
      ((physical_cut_contains_parent_entropy hr i P hZ).trans (entropy_is_spoke P))
  have hm (e : Edge r) : parentEdgeMass Q e=edgeMass P e :=
    (hQ e).trans (lawPhysicalCut_edge_readback hr i P hZ e)
  refine ⟨Q,hQ,he,hL,hR,?_,?_⟩
  · have hh := deficit_split_at_physical_transport Q hEnt
    simp_rw [hm,he] at hh
    exact hh
  · have hh := exact_rooted_complement_split Q none (other_mem.mpr (hub_not_mem_shore i))
    simp_rw [hm] at hh
    exact hh

theorem actual_parallel_preserves_deficit_and_root_complement {r : ℕ}
    {L : Edge r→Type*} [∀ e,Fintype (L e)] (P : LabelLaw L) (v : Node r) :
    IsGreatest {H : ℝ | ∃ Q : LabelLaw L,sameLabelMarginals P Q ∧ labelEntropy Q=H}
      (labelEntropy (liftLabels P)) ∧
    labelF P-labelEntropy (liftLabels P)=D (collapse P) ∧
    W (collapse P) v≤labelW P v :=
  ⟨actual_label_fibre_max_entropy P,lift_exact_deficit P,actual_label_W_dominates P v⟩

#print axioms physical_zero_spoke_mass_determines_parent_weight
#print axioms same_tight_physical_edges_determine_entropy
#print axioms original_actual_tight_deficit_and_root
#print axioms actual_parallel_preserves_deficit_and_root_complement
end
end MFS.OddWheelLabelled
