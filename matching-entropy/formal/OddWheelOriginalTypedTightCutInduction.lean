import OddWheelTypedChildRootCharge

/-! Source-faithful L34 induction. Only the simple smaller-wheel predicate
is the induction hypothesis. It is lifted to genuine labelled child fibre
maxima by the independently proved exact parallel-label identity, not by
assuming the main labelled theorem on the current size. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelRooted MFS.OddWheelCurvature MFS.OddWheelActualInterior
open MFS.OddWheelCutLabelEntropy
open Finset Set
open scoped BigOperators
noncomputable section
variable {r t : ℕ} {U : Finset (Node r)}

local instance {r : ℕ} (e : Edge r) (v : Node r) : Decidable (incident e v) :=
  Classical.propDecidable _
local instance {r : ℕ} (S : Finset (Node r)) (e : Edge r) : Decidable (crossing S e) :=
  Classical.propDecidable _

theorem typed_child_bound_from_simple (M : @ChildEndpointModel r t U) (ht : 1≤t)
    (p₀ p : CutSide U→ℝ) (hp : p∈sideFibre p₀) (hMax : IsMaxOn ent (sideFibre p₀) p)
    (v : Node t) (star : Edge r→Prop) [DecidablePred star]
    (hStar : ∀ a : PhysicalLabel U,incident (M.edge a) v↔star a.val)
    (hSimple : ∀ L : Law t,D L≤K0*W L v) :
    (∑ e,f (childEdgeMass p e))-ent p≤K0*(∑ e,if star e then 0 else b (childEdgeMass p e)) := by
  let P := transportChildLaw M ht p (side_fibre_mem.mp hp).1 (side_fibre_mem.mp hp).2.1
  have hMax' := typed_child_fibre_max_transports M ht p₀ p hp hMax
  have he : labelEntropy (liftLabels P)=ent p := (actual_label_fibre_max_entropy P).unique hMax'
  have hK : 0≤K0 := by linarith only [K0_bounds.1]
  have h : labelF P-ent p≤K0*labelW P v := by
    rw [← he,lift_exact_deficit P]
    exact (hSimple (collapse P)).trans (mul_le_mul_of_nonneg_left (actual_label_W_dominates P v) hK)
  simpa only [P,child_F_eq_typed M ht p,child_W_eq_typed M ht p _ _ v star hStar] using h

theorem normalized_typed_boundary_for_induction {q : ℕ} (hq : 1≤q)
    (P : Law (q+1)) (hZ : spoke P (parent1 q)=0)
    (hSmall : ∀ L : Law q,D L≤K0*W L none) : D P≤K0*W P none := by
  obtain ⟨Q,hQ,_,hL,hR,hD,hW⟩ :=
    original_actual_tight_deficit_and_root (show 2≤q+1 by omega) (parent1 q) P hZ
  obtain ⟨hpL,hpR⟩ := same_parent_to_same_sides (lawToPhysicalCut (show 2≤q+1 by omega) (parent1 q) P hZ) Q hQ
  have h₁ := typed_child_bound_from_simple (interiorEndpointModel q) (by decide) _ _ hpL hL none
    (crossing (shore (parent1 q))) (child_projection_incident_at_ghost (interiorEndpointModel q))
    (fun L=>((three_original_all_laws L).2 none).2)
  have hStar (a : PhysicalLabel (other (shore (parent1 q)))) :
      incident ((exteriorEndpointModel hq).edge a) none↔incident a.val none :=
    child_projection_incident_at_retained (exteriorEndpointModel hq) a none
      (other_mem.mpr (hub_not_mem_shore (parent1 q)))
  have h₂ := typed_child_bound_from_simple (exteriorEndpointModel hq) hq _ _ hpR hR none
    (fun e=>incident e none) hStar hSmall
  rw [hD,hW]
  simpa only [mul_add] using add_le_add h₁ h₂

theorem actual_tight_cut_hub_induction (r : ℕ) : 1≤r → ∀ P : Law r,D P≤K0*W P none := by
  induction r with
  | zero => intro h; omega
  | succ q ih =>
    intro _ P
    cases q with
    | zero => exact ((three_original_all_laws P).2 none).2
    | succ k =>
      obtain ⟨Q,hQ⟩ := score_maximum P
      have hq : D Q≤K0*W Q none := by
        by_cases hp : ∀ i,0<spoke Q i
        · have hf := (original_L30 (by omega) Q hp hQ).2.2.2
          exact sub_nonpos.mp ((hub_difference Q).le.trans hf)
        · push Not at hp
          obtain ⟨i,hi⟩ := hp
          let s := i-parent1 (k+1)
          have hs : rotate s (parent1 (k+1))=i := by
            change parent1 (k+1)+(i-parent1 (k+1))=i
            abel
          obtain ⟨R,hR,hRm⟩ := rotate_actual_law Q s
          have hz := hR (parent1 (k+1))
          rw [hs,le_antisymm hi (spoke_nonneg Q i)] at hz
          obtain ⟨hD,hW⟩ := rotate_hub_invariant Q R s hRm
          rw [← hD,← hW]
          exact normalized_typed_boundary_for_induction (by omega) R hz (ih (by omega))
      have h := hQ P
      rw [← hub_difference P,← hub_difference Q] at h
      exact sub_nonpos.mp (h.trans (sub_nonpos.mpr hq))

theorem actual_tight_cut_all_simple_roots {r : ℕ} (hr : 1≤r) (P : Law r) (v : Node r) :
    D P≤K0*W P v := by
  have h := actual_tight_cut_hub_induction r hr P
  cases v with
  | none => exact h
  | some k =>
    exact h.trans (mul_le_mul_of_nonneg_left (actual_hub_is_worst hr P k)
      (by linarith only [K0_bounds.1]))

theorem original_L34_all_parallel_extensions {r : ℕ} (hr : 1≤r) {L : Edge r→Type*}
    [∀ e,Fintype (L e)] (P : LabelLaw L) :
    ∃ H, IsGreatest {h : ℝ | ∃ Q : LabelLaw L,sameLabelMarginals P Q ∧ labelEntropy Q=h} H ∧
      (∀ v : Node r,labelF P-H≤K0*labelW P v) := by
  refine ⟨labelEntropy (liftLabels P),actual_label_fibre_max_entropy P,fun v=>?_⟩
  rw [lift_exact_deficit P]
  exact (actual_tight_cut_all_simple_roots hr (collapse P) v).trans
    (mul_le_mul_of_nonneg_left (actual_label_W_dominates P v) (by linarith only [K0_bounds.1]))

#print axioms typed_child_bound_from_simple
#print axioms normalized_typed_boundary_for_induction
#print axioms actual_tight_cut_hub_induction
#print axioms actual_tight_cut_all_simple_roots
#print axioms original_L34_all_parallel_extensions
end
end MFS.OddWheelLabelled
