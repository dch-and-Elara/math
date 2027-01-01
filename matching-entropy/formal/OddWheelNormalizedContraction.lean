import OddWheelActualBoundaryCut

/-! C339 L34 genuine smaller-wheel law for the original zero-spoke cut,
first with center at the literal index one. Rim edge labels not internal to the
cut are transported bijectively; the three spokes at the contracted rim
vertex merge into a single spoke. The opposite child has two complementary
pairing probabilities. This file does not assert the parallel extension. -/
namespace MFS.OddWheelRooted
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelWorstRoot.Coordinates.AffineChart
open MFS.OddWheelCurvature
open Finset
open scoped BigOperators
noncomputable section

def parent0 (q : ℕ) : Vertex (q+1) := ⟨0,by omega⟩
def parent1 (q : ℕ) : Vertex (q+1) := ⟨1,by omega⟩
def parent2 (q : ℕ) : Vertex (q+1) := ⟨2,by omega⟩
def childRimLift {q : ℕ} (j : Vertex q) : Vertex (q+1) := j.succ.succ
theorem child_lift_injective (q : ℕ) : Function.Injective (@childRimLift q) := by
  intro i j h
  have e := congrArg Fin.val h
  apply Fin.ext
  change i.val+1+1=j.val+1+1 at e
  omega
@[simp] theorem child_lift_zero (q : ℕ) : childRimLift (zero q)=parent2 q := rfl
@[simp] theorem pred_parent1 (q : ℕ) : pred (parent1 q)=parent0 q := by
  apply Fin.ext
  rfl
@[simp] theorem pred_parent2 (q : ℕ) : pred (parent2 q)=parent1 q := by
  apply Fin.ext
  rfl
@[simp] theorem child_lift_pred_zero (q : ℕ) :
    childRimLift (pred (zero q))=pred (parent0 q) := by
  apply Fin.ext
  change 2*q+1+1=2*(q+1)
  omega

theorem child_lift_pred {q : ℕ} (j : Vertex q) (hj : j≠zero q) :
    childRimLift (pred j)=pred (childRimLift j) := by
  have hn : j.val≠0 := fun h=>hj (Fin.ext h)
  apply Fin.ext
  change (if j.val=0 then 2*q else j.val-1)+1+1 =
    (if j.val+1+1=0 then 2*(q+1) else j.val+1+1-1)
  rw [if_neg hn,if_neg (by omega)]
  omega

theorem parent_sum_split {q : ℕ} {T : Type*} [AddCommMonoid T] (u : Vertex (q+1)→T) :
    (∑ i,u i)=u (parent0 q)+u (parent1 q)+∑ j : Vertex q,u (childRimLift j) := by
  calc
    _ = u (parent0 q)+∑ j : Fin ((2*q+1)+1),u j.succ :=
      Fin.sum_univ_succ (n:=(2*q+1)+1) u
    _ = u (parent0 q)+(u (parent1 q)+∑ j : Vertex q,u (childRimLift j)) := by
      congr 1
      exact Fin.sum_univ_succ (n:=2*q+1) (fun j : Fin ((2*q+1)+1)=>u j.succ)
    _ = _ := (add_assoc _ _ _).symm

theorem rim_mass_nonneg {r : ℕ} (P : Law r) (i : Vertex r) : 0≤rimMass P i := by
  unfold rimMass
  apply Finset.sum_nonneg
  intro m _
  split
  · exact P.nonneg m
  · exact le_rfl

theorem rim_mass_le_one {r : ℕ} (P : Law r) (i : Vertex r) : rimMass P i≤1 := by
  unfold rimMass
  rw [← P.total]
  apply Finset.sum_le_sum
  intro m _
  split
  · exact le_rfl
  · exact P.nonneg m

theorem normalized_collapsed_law {q : ℕ} (P : Law (q+1)) (hZ : spoke P (parent1 q)=0) :
    ∃ Q : Law q, (∀ j,rimMass Q j=rimMass P (childRimLift j)) ∧
      (∀ j≠zero q,spoke Q j=spoke P (childRimLift j)) ∧
      spoke Q (zero q)=spoke P (parent0 q)+spoke P (parent1 q)+spoke P (parent2 q) ∧
      rimMass P (parent0 q)+rimMass P (parent1 q)=1 := by
  have h1 := spoke_from_rim P (parent1 q)
  rw [pred_parent1] at h1
  have h01 : rimMass P (parent0 q)+rimMass P (parent1 q)=1 := by linarith only [hZ,h1]
  let y : Vect q := fun j=>rimMass P (childRimLift j)
  have hsum : ∑ j,y j=(q:ℝ) := by
    have h := parent_sum_split (rimMass P)
    rw [total_rim_mass P] at h
    push_cast at h
    change (q:ℝ)+1=rimMass P (parent0 q)+rimMass P (parent1 q)+∑ j,y j at h
    linarith only [h,h01]
  let p := rimSpokeEquiv q (⟨y,hsum⟩ : Plane q q)
  have h0 : p.val (zero q)=spoke P (parent0 q)+spoke P (parent1 q)+spoke P (parent2 q) := by
    change 1-y (pred (zero q))-y (zero q)=_
    simp only [y,child_lift_zero,child_lift_pred_zero]
    have hl := spoke_from_rim P (parent0 q)
    have hr := spoke_from_rim P (parent2 q)
    rw [pred_parent2] at hr
    linarith only [hl,hr,hZ,h01]
  have hj (j : Vertex q) (hne : j≠zero q) : p.val j=spoke P (childRimLift j) := by
    change 1-y (pred j)-y j=_
    simp only [y,child_lift_pred j hne,← spoke_from_rim]
  have hn (j : Vertex q) : 0≤p.val j := by
    by_cases h : j=zero q
    · rw [h,h0]
      exact add_nonneg (add_nonneg (spoke_nonneg P _) (spoke_nonneg P _)) (spoke_nonneg P _)
    · rw [hj j h]
      exact spoke_nonneg P _
  obtain ⟨Q,hQ⟩ := law_for_every_spoke_vector p.val hn p.property
  have hy : rimMass Q=y := by
    apply rimMap_injective q
    funext j
    rw [rimToSpoke_apply,← spoke_from_rim]
    exact hQ j
  exact ⟨Q,congrFun hy,fun j he=>(hQ j).trans (hj j he),(hQ _).trans h0,h01⟩

theorem two_internal_pair_deficit_is_complement {a b' : ℝ} (h : a+b'=1) :
    f a+f b'=b a+b b' := by
  have ha : 1-b'=a := by linarith only [h]
  have hb : 1-a=b' := by linarith only [h]
  simp [f,b,ha,hb,add_comm]

/-- Actual smaller law, same estimands, no supplied contraction/marginal
correspondence and no assumed bound on the opposite two-label child. -/
theorem normalized_cut_rooted_split {q : ℕ} (P : Law (q+1)) (hZ : spoke P (parent1 q)=0) :
    ∃ Q : Law q, (∀ j,rimMass Q j=rimMass P (childRimLift j)) ∧
      D P=D Q+(f (rimMass P (parent0 q))+f (rimMass P (parent1 q))) ∧
      W P none=W Q none+(b (rimMass P (parent0 q))+b (rimMass P (parent1 q))) ∧
      f (rimMass P (parent0 q))+f (rimMass P (parent1 q)) =
        b (rimMass P (parent0 q))+b (rimMass P (parent1 q)) := by
  obtain ⟨Q,hQ,_,_,h01⟩ := normalized_collapsed_law P hZ
  refine ⟨Q,hQ,?_,?_,two_internal_pair_deficit_is_complement h01⟩
  · simp only [D_is_rim]
    rw [parent_sum_split (fun i=>f (rimMass P i))]
    simp only [hQ]
    ac_rfl
  · simp only [W_hub]
    rw [parent_sum_split (fun i=>b (rimMass P i))]
    simp only [hQ]
    ac_rfl

theorem normalized_boundary_from_smaller {q : ℕ} (P : Law (q+1)) (hZ : spoke P (parent1 q)=0)
    (hQ : ∀ Q : Law q,D Q≤K0*W Q none) : D P≤K0*W P none := by
  obtain ⟨Q,_,hD,hW,hO⟩ := normalized_cut_rooted_split P hZ
  have hnon (i : Vertex (q+1)) : 0≤b (rimMass P i) :=
    Real.negMulLog_nonneg (sub_nonneg.mpr (rim_mass_le_one P i))
      (by linarith only [rim_mass_nonneg P i])
  have h := hQ Q
  rw [hD,hW,hO,mul_add]
  have hm := mul_le_mul_of_nonneg_right K0_bounds.1.le
    (add_nonneg (hnon (parent0 q)) (hnon (parent1 q)))
  simpa only [one_mul] using add_le_add h hm

#print axioms child_lift_injective
#print axioms normalized_collapsed_law
#print axioms normalized_cut_rooted_split
#print axioms normalized_boundary_from_smaller
end
end MFS.OddWheelRooted
