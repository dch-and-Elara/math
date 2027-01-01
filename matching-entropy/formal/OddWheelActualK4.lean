import OddWheelActualInterior
import OddWheelThreeChoiceAnalytic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases

/-! C339 L32 first half. The three-colour inequality is proved on true
K4 matching laws, including boundary, and checked at every actual root. -/
namespace MFS.OddWheelRooted
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open MFS.OddWheelWorstRoot.Coordinates.AffineChart
open MFS.OddWheelCurvature MFS.OddWheelActualInterior
open MFS.OddWheelThreeChoiceAnalytic
open Finset Set
open scoped BigOperators
noncomputable section

abbrev Node (r : ℕ) := Option (Vertex r)
abbrev Edge (r : ℕ) := Sum (Vertex r) (Vertex r)
def source {r : ℕ} : Edge r → Node r
  | .inl _ => none
  | .inr i => some i
def target {r : ℕ} : Edge r → Node r
  | .inl i => some i
  | .inr i => some (next i)
def incident {r : ℕ} (e : Edge r) (v : Node r) : Prop :=
  source e=v ∨ target e=v
def edgeMass {r : ℕ} (P : Law r) : Edge r → ℝ
  | .inl i => spoke P i
  | .inr i => rimMass P i
def f (x : ℝ) : ℝ := Real.negMulLog x
def b (x : ℝ) : ℝ := Real.negMulLog (1-x)
def entropy {r : ℕ} (P : Law r) : ℝ := ∑ m,f (P.weight m)
def spokeEntropy {r : ℕ} (P : Law r) : ℝ := ∑ i,f (spoke P i)
def F {r : ℕ} (P : Law r) : ℝ := ∑ e,f (edgeMass P e)
def D {r : ℕ} (P : Law r) : ℝ := F P-spokeEntropy P
def W {r : ℕ} (P : Law r) (v : Node r) : ℝ := by
  classical
  exact ∑ e,if incident e v then 0 else b (edgeMass P e)

theorem entropy_is_spoke {r : ℕ} (P : Law r) : entropy P=spokeEntropy P := by
  unfold entropy spokeEntropy
  rw [← ((matchingEquiv r).symm.sum_comp fun m => f (P.weight m))]
  simp only [spoke_weight]
  rfl

theorem entropy_is_fibre_max {r : ℕ} (P : Law r) :
    IsGreatest {h : ℝ | ∃ Q : Law r, edgeMass Q=edgeMass P ∧ entropy Q=h}
      (spokeEntropy P) := by
  refine ⟨⟨P,rfl,entropy_is_spoke P⟩,?_⟩
  rintro h ⟨Q,hQ,rfl⟩
  have hh : ∀ i,spoke Q i=spoke P i := fun i => congrFun hQ (.inl i)
  rw [entropy_is_spoke]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>congrArg f (hh i)))

theorem D_is_rim {r : ℕ} (P : Law r) : D P=∑ i,f (rimMass P i) := by
  unfold D F spokeEntropy
  rw [Fintype.sum_sum_type]
  change (∑ i,f (spoke P i))+(∑ i,f (rimMass P i))-(∑ i,f (spoke P i))=_
  ring

theorem W_hub {r : ℕ} (P : Law r) : W P none=∑ i,b (rimMass P i) := by
  unfold W
  rw [Fintype.sum_sum_type]
  simp [incident,source,target,edgeMass]

theorem hub_difference {r : ℕ} (P : Law r) :
    D P-K0*W P none=score (rimMass P) := by
  rw [D_is_rim,W_hub,Finset.mul_sum,← Finset.sum_sub_distrib]
  rfl

theorem spoke_sum {r : ℕ} (P : Law r) : ∑ i,spoke P i=1 := by
  simp only [spoke_weight]
  change (∑ i, P.weight ((matchingEquiv r).symm i))=1
  rw [((matchingEquiv r).symm.sum_comp P.weight)]
  exact P.total
theorem spoke_nonneg {r : ℕ} (P : Law r) (i : Vertex r) : 0≤spoke P i := by
  rw [spoke_weight]
  exact P.nonneg _
theorem spoke_le_one {r : ℕ} (P : Law r) (i : Vertex r) : spoke P i≤1 := by
  calc
    _ ≤ ∑ j,spoke P j := Finset.single_le_sum (fun j _=>spoke_nonneg P j) (mem_univ i)
    _ = 1 := spoke_sum P

theorem signedRim_on_law {r : ℕ} (P : Law r) : signedRim (spoke P)=rimMass P := by
  funext i
  let q : Matching r→ℝ := fun m=>if m.rim i=true then P.weight m else 0
  change (∑ j,if canonicalRim j i=true then spoke P j else 0)=∑ m,q m
  rw [← ((matchingEquiv r).symm.sum_comp q)]
  simp only [spoke_weight]
  rfl

def simplex (r : ℕ) : Set (Vect r) :=
  {p | (∀ i,p i∈Set.Icc 0 1) ∧ (∑ i,p i)=1}

theorem compact_simplex (r : ℕ) : IsCompact (simplex r) := by
  have he : simplex r = (Set.univ.pi (fun _ : Vertex r=>Set.Icc (0:ℝ) 1)) ∩
      {p : Vect r | (∑ i,p i)=1} := by
    ext p
    simp only [simplex,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_pi,Set.mem_univ,true_implies]
  rw [he]
  have hc : Continuous (fun p : Vect r=>∑ i,p i) :=
    continuous_finsetSum _ (fun i _=>continuous_apply i)
  exact (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right (isClosed_eq hc continuous_const)

theorem score_maximum {r : ℕ} (P : Law r) : ∃ Q : Law r, Maximal Q := by
  have hmem (Q : Law r) : spoke Q∈simplex r :=
    ⟨fun i=>⟨spoke_nonneg Q i,spoke_le_one Q i⟩,spoke_sum Q⟩
  have hc (i : Vertex r) : Continuous (fun p : Vect r=>signedRim p i) := by
    unfold signedRim
    apply continuous_finsetSum
    intro j _
    by_cases h : canonicalRim j i=true
    · simpa only [h,if_true] using (continuous_apply j : Continuous (fun p : Vect r=>p j))
    · simp [h,continuous_const]
  have hc' : Continuous (fun p : Vect r=>score (signedRim p)) :=
    continuous_finsetSum _ (fun i _=>continuous_phi.comp (hc i))
  obtain ⟨p,hp,hm⟩ := (compact_simplex r).exists_isMaxOn ⟨spoke P,hmem P⟩ hc'.continuousOn
  obtain ⟨Q,hQ⟩ := law_for_every_spoke_vector p (fun i=>(hp.1 i).1) hp.2
  refine ⟨Q,fun T=>?_⟩
  have h1 : spoke Q=p := funext hQ
  have h2 : signedRim p=rimMass Q := h1 ▸ signedRim_on_law Q
  have h := hm (hmem T)
  change score (signedRim (spoke T))≤score (signedRim p) at h
  rwa [h2,signedRim_on_law T] at h

private theorem pred3_inv : ∀ j : Vertex 1,next (pred j)=j := by decide
private theorem next3_inv : ∀ j : Vertex 1,pred (next j)=j := by decide
private theorem next3_ne : ∀ j : Vertex 1,next j≠j := by decide
private theorem pred3_ne : ∀ j : Vertex 1,pred j≠j := by decide
private theorem three_incidence : ∀ j i : Vertex 1, canonicalRim j i=true ↔ j=pred i :=
  by decide
private theorem three_missed_rim :
    ∀ j i : Vertex 1, ¬(some i=(some j : Node 1) ∨ some (next i)=some j) ↔ pred i=j :=
  by decide
private def pred3 : Vertex 1 ≃ Vertex 1 := ⟨pred,next,pred3_inv,next3_inv⟩

theorem three_pair_marginal (P : Law 1) (i : Vertex 1) : rimMass P i=spoke P (pred i) := by
  rw [← signedRim_on_law P]
  simp only [signedRim,three_incidence,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem three_all_roots (P : Law 1) (v : Node 1) :
    D P=spokeEntropy P ∧ W P v=∑ i,b (spoke P i) := by
  have he : ∀ (u : ℝ→ℝ), (∑ i,u (rimMass P i))=∑ i,u (spoke P i) := by
    intro u
    simp only [three_pair_marginal]
    exact pred3.sum_comp (fun i=>u (spoke P i))
  refine ⟨(D_is_rim P).trans (he f),?_⟩
  cases v with
  | none => exact (W_hub P).trans (he b)
  | some j =>
    classical
    unfold W
    rw [Fintype.sum_sum_type]
    have hz : (none : Node 1)≠some j := by intro h; cases h
    simp only [incident,source,target,edgeMass,hz,Option.some.injEq,false_or]
    have hright : (∑ i : Vertex 1, if i=j ∨ next i=j then 0 else b (rimMass P i))=
        b (spoke P j) := by
      calc
        _ = ∑ i : Vertex 1,if pred i=j then b (spoke P (pred i)) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          have hh : ¬(i=j ∨ next i=j) ↔ pred i=j := by simpa using three_missed_rim j i
          by_cases h : i=j ∨ next i=j
          · simp [h,show ¬pred i=j from fun u=>hh.mpr u h]
          · simp [h,hh.mp h,three_pair_marginal]
        _ = ∑ i : Vertex 1,if i=j then b (spoke P i) else 0 :=
          pred3.sum_comp (fun i=>if i=j then b (spoke P i) else 0)
        _ = b (spoke P j) := by simp
    rw [hright]
    have hrest : (∑ i : Vertex 1,if i=j then 0 else b (spoke P i)) =
        ∑ i ∈ (Finset.univ.erase j), b (spoke P i) := by
      have hfilter : (Finset.univ.filter (fun i : Vertex 1=>i≠j))=univ.erase j := by
        ext i
        simp
      calc
        _ = ∑ i : Vertex 1, if i≠j then b (spoke P i) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i=j <;> simp [h]
        _ = _ := by rw [← Finset.sum_filter,hfilter]
    rw [hrest,Finset.sum_erase_add _ _ (Finset.mem_univ j)]

private theorem sum_cycle {A : Type} [AddCommMonoid A] (u : Vertex 1→A) (j : Vertex 1) :
    (∑ i,u i)=u j+u (pred j)+u (next j) := by
  have p0 : pred (r:=1) 0=2 := by decide
  have p1 : pred (r:=1) 1=0 := by decide
  have p2 : pred (r:=1) 2=1 := by decide
  have n0 : next (r:=1) 0=1 := by decide
  have n1 : next (r:=1) 1=2 := by decide
  have n2 : next (r:=1) 2=0 := by decide
  change (∑ i : Fin 3,u i)=_
  rw [Fin.sum_univ_three]
  change Fin 3 at j
  fin_cases j
  · change u 0+u 1+u 2 = u 0+u (pred 0)+u (next 0)
    simp only [p0,n0]
    ac_rfl
  · change u 0+u 1+u 2 = u 1+u (pred 1)+u (next 1)
    simp only [p1,n1]
    ac_rfl
  · change u 0+u 1+u 2 = u 2+u (pred 2)+u (next 2)
    simp only [p2,n2]
    ac_rfl

private theorem sum_one_exception (u : Vertex 1→ℝ) (j : Vertex 1) (a : ℝ)
    (ha : ∀ i≠j,u i=a) : (∑ i,u i)=2*a+u j := by
  rw [sum_cycle u j,ha _ (pred3_ne j),ha _ (next3_ne j)]
  ring

private theorem phi_zero : phi 0=0 := by simp [phi]
private theorem phi_pair_nonpos {a : ℝ} (ha : a∈Set.Icc 0 1) : phi a+phi (1-a)≤0 := by
  have hn : 0≤Real.negMulLog a+Real.negMulLog (1-a) :=
    add_nonneg (Real.negMulLog_nonneg ha.1 ha.2)
      (Real.negMulLog_nonneg (by linarith only [ha.2]) (by linarith only [ha.1]))
  calc
    _ = (1-K0)*(Real.negMulLog a+Real.negMulLog (1-a)) := by
      unfold phi
      rw [show (1-(1-a):ℝ)=a by ring]
      ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [K0_bounds.1]) hn

theorem three_boundary (P : Law 1) (j : Vertex 1) (hj : spoke P j=0) :
    score (rimMass P)≤0 := by
  let k := next j
  have hk : rimMass P k=0 := by rw [three_pair_marginal,next3_inv j,hj]
  have hs := total_rim_mass P
  rw [sum_cycle _ k,hk,zero_add] at hs
  have hs' : rimMass P (next k)=1-rimMass P (pred k) := by
    norm_num at hs
    linarith only [hs]
  have ha : rimMass P (pred k)∈Set.Icc 0 1 := by
    rw [three_pair_marginal]
    exact ⟨spoke_nonneg P _,spoke_le_one P _⟩
  unfold score
  rw [sum_cycle _ k,hk,phi_zero,zero_add,hs']
  exact phi_pair_nonpos ha

theorem three_interior (P : Law 1) (hp : ∀ i,0<spoke P i) (hm : Maximal P) :
    score (rimMass P)≤0 := by
  have hp' (i : Vertex 1) : 0<rimMass P i := by rw [three_pair_marginal]; exact hp _
  have he (i j : Vertex 1) : deriv phi (rimMass P i)=deriv phi (rimMass P j) :=
    stationary_at_actual_max (by decide) P hp hm i j
  by_cases hh : ∃ j,z0<rimMass P j
  · obtain ⟨j,hj⟩ := hh
    let a := rimMass P (pred j)
    have hl (i : Vertex 1) (hne : i≠j) : rimMass P i∈Ioc 0 z0 :=
      ⟨hp' i,le_of_not_gt (fun hi=>hne (at_most_one_high (by decide) P hp hm i j hi hj))⟩
    have ha' (i : Vertex 1) (hne : i≠j) : rimMass P i=a :=
      actual_der_low_strict.injOn (hl i hne) (hl _ (pred3_ne j)) (he i (pred j))
    have htotal := total_rim_mass P
    rw [sum_one_exception (rimMass P) j a ha'] at htotal
    have hb : rimMass P j=1-2*a := by
      norm_num at htotal
      linarith only [htotal]
    have ha : a∈Set.Icc 0 (1/3) :=
      ⟨(hp' _).le,by linarith only [hj,hb,z0_bounds.1]⟩
    unfold score
    rw [sum_one_exception (fun i=>phi (rimMass P i)) j (phi a)
      (fun i h=>congrArg phi (ha' i h)),hb]
    exact two_equal_profile_nonpos ha
  · have hl (i : Vertex 1) : rimMass P i∈Ioc 0 z0 :=
      ⟨hp' i,le_of_not_gt (fun hi=>hh ⟨i,hi⟩)⟩
    have heq (i : Vertex 1) : rimMass P i=rimMass P 0 :=
      actual_der_low_strict.injOn (hl i) (hl 0) (he i 0)
    have ht := total_rim_mass P
    simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    have hthird : rimMass P 0=1/3 := by norm_num at ht; linarith only [ht]
    simp only [score,heq,hthird,phi_third,Finset.sum_const_zero,le_refl]

theorem three_original_all_laws (P : Law 1) :
    D P=spokeEntropy P ∧ ∀ v : Node 1, (W P v=∑ i,b (spoke P i)) ∧ D P≤K0*W P v := by
  obtain ⟨Q,hQ⟩ := score_maximum P
  have hn : score (rimMass Q)≤0 := by
    by_cases h : ∀ i,0<spoke Q i
    · exact three_interior Q h hQ
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact three_boundary Q j (le_antisymm hj (spoke_nonneg Q j))
  have hm := (hQ P).trans hn
  refine ⟨(three_all_roots P none).1,fun v=>⟨(three_all_roots P v).2,?_⟩⟩
  have hsame : W P none=W P v := (three_all_roots P none).2.trans (three_all_roots P v).2.symm
  exact sub_nonpos.mp (by simpa only [hsame] using (hub_difference P).le.trans hm)

theorem three_uniform_sharp :
    ∃ P : Law 1, (∀ i,spoke P i=1/3) ∧ ∀ v : Node 1, 0<W P v ∧ D P=K0*W P v := by
  obtain ⟨P,hP⟩ := law_for_every_spoke_vector (fun _ : Vertex 1=>(1:ℝ)/3)
    (by intro; norm_num) (by norm_num)
  refine ⟨P,hP,fun v=>⟨?_,?_⟩⟩
  · rw [(three_all_roots P v).2]
    have hpos : 0<b ((1:ℝ)/3) := by
      unfold b
      rw [show (1-(1:ℝ)/3)=2/3 by norm_num]
      unfold Real.negMulLog
      have hlog := Real.log_neg (show (0:ℝ)<2/3 by norm_num) (show (2:ℝ)/3<1 by norm_num)
      rw [neg_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (show (0:ℝ)<2/3 by norm_num) hlog)
    simp only [hP,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    positivity
  · have hL := hub_difference P
    have hsame : W P none=W P v := (three_all_roots P none).2.trans (three_all_roots P v).2.symm
    simp only [hsame,score,three_pair_marginal,hP,phi_third,Finset.sum_const_zero] at hL
    exact sub_eq_zero.mp hL
#print axioms entropy_is_fibre_max
#print axioms compact_simplex
#print axioms score_maximum
#print axioms three_all_roots
#print axioms three_boundary
#print axioms three_interior
#print axioms three_original_all_laws
#print axioms three_uniform_sharp
end
end MFS.OddWheelRooted
