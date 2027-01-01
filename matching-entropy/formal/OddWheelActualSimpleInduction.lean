import OddWheelNormalizedContraction
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

/-! C339 exact simple-wheel hub induction. A finite cyclic rotation makes
the boundary center the actual vertex one without changing rooted quantities.
This leaf does not claim arbitrary roots or labelled extensions. -/
namespace MFS.OddWheelRooted
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelWorstRoot.Coordinates.AffineChart
open MFS.OddWheelCurvature MFS.OddWheelActualInterior
open Finset
open scoped BigOperators
noncomputable section

theorem pred_as_sub_one {r : ℕ} (i : Vertex r) : pred i=i-1 := by
  apply Fin.ext
  by_cases h : i=0
  · subst i
    change 2*r=((0:Vertex r)-1).val
    rw [zero_sub,Fin.coe_neg_one]
  · rw [Fin.val_sub_one_of_ne_zero h]
    have h' : i.val≠0 := fun ha=>h (Fin.ext ha)
    change (if i.val=0 then 2*r else i.val-1)=i.val-1
    rw [if_neg h']

def rotate {r : ℕ} (s : Vertex r) : Vertex r ≃ Vertex r where
  toFun i := i+s
  invFun i := i-s
  left_inv i := add_sub_cancel_right i s
  right_inv i := sub_add_cancel i s

@[simp] theorem rotate_apply {r : ℕ} (s i : Vertex r) : rotate s i=i+s := rfl

theorem rotate_pred {r : ℕ} (s i : Vertex r) : rotate s (pred i)=pred (rotate s i) := by
  simp only [pred_as_sub_one,rotate_apply]
  abel

theorem rotate_actual_law {r : ℕ} (P : Law r) (s : Vertex r) :
    ∃ Q : Law r, (∀ j,spoke Q j=spoke P (rotate s j)) ∧
      (∀ j,rimMass Q j=rimMass P (rotate s j)) := by
  let e := rotate s
  let p : Vect r := fun j=>spoke P (e j)
  have hm : (∑ j,p j)=1 := (e.sum_comp (spoke P)).trans (spoke_sum P)
  obtain ⟨Q,hQ⟩ := law_for_every_spoke_vector p (fun _=>spoke_nonneg P _) hm
  have hR : rimMass Q=fun j=>rimMass P (e j) := by
    apply rimMap_injective r
    funext j
    change 1-rimMass Q (pred j)-rimMass Q j=1-rimMass P (e (pred j))-rimMass P (e j)
    rw [← spoke_from_rim Q j,show e (pred j)=pred (e j) from rotate_pred _ _,
      ← spoke_from_rim P (e j)]
    exact hQ j
  exact ⟨Q,hQ,congrFun hR⟩

theorem rotate_hub_invariant {r : ℕ} (P Q : Law r) (s : Vertex r)
    (hR : ∀ j,rimMass Q j=rimMass P (rotate s j)) :
    D Q=D P ∧ W Q none=W P none := by
  constructor
  · simp only [D_is_rim,hR]
    exact (rotate s).sum_comp (fun i=>f (rimMass P i))
  · simp only [W_hub,hR]
    exact (rotate s).sum_comp (fun i=>b (rimMass P i))

theorem arbitrary_center_boundary_from_smaller {q : ℕ} (P : Law (q+1))
    (i : Vertex (q+1)) (hi : spoke P i=0)
    (hS : ∀ Q : Law q,D Q≤K0*W Q none) : D P≤K0*W P none := by
  let s := i-parent1 q
  have hs : rotate s (parent1 q)=i := by change parent1 q+(i-parent1 q)=i; abel
  obtain ⟨Q,hQ,hR⟩ := rotate_actual_law P s
  have hz := hQ (parent1 q)
  rw [hs,hi] at hz
  obtain ⟨hD,hW⟩ := rotate_hub_invariant P Q s hR
  rw [← hD,← hW]
  exact normalized_boundary_from_smaller Q hz hS

theorem actual_simple_wheel_hub (r : ℕ) : 1≤r → ∀ P : Law r,D P≤K0*W P none := by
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
          exact arbitrary_center_boundary_from_smaller Q i (le_antisymm hi (spoke_nonneg Q i))
            (ih (by omega))
      have h := hQ P
      rw [← hub_difference P,← hub_difference Q] at h
      exact sub_nonpos.mp (h.trans (sub_nonpos.mpr hq))

#print axioms rotate_actual_law
#print axioms rotate_hub_invariant
#print axioms arbitrary_center_boundary_from_smaller
#print axioms actual_simple_wheel_hub
end
end MFS.OddWheelRooted
