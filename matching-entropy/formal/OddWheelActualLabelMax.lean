import OddWheelActualLabelLift

/-! Original L9: maximum entropy over the exact prescribed labelled edge
marginal, including deleted edges. The comparison is on the true distribution
of matching plus selected labels. No abstract entropy maximum is assumed. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open MFS.OddWheelCurvature MFS.OddWheelFiniteProductLift
open Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {L : Edge r→Type*} [∀ e,Fintype (L e)]

def sameLabelMarginals (P Q : LabelLaw L) : Prop :=
  ∀ e (a : L e),labelMass Q e a=labelMass P e a

def labelRead {A : Type*} (g : A→ℝ) : Option A→ℝ
  | none => 0
  | some a => g a

theorem actual_label_expectation (P : LabelLaw L) (e : Edge r) (g : L e→ℝ) :
    (∑ m,∑ z : Choices L,P.weight m z*labelRead g (z e))=
      ∑ a : L e,labelMass P e a*g a := by
  classical
  have h (m : Matching r) (z : Choices L) : P.weight m z*labelRead g (z e) =
      ∑ a : L e,(if z e=some a then P.weight m z else 0)*g a := by
    cases hz : z e with
    | none => simp [labelRead]
    | some a =>
      calc
        _ = ∑ b : L e,if a=b then P.weight m z*g b else 0 := by simp [labelRead]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases h : a=b <;> simp [h]
  calc
    _ = ∑ m,∑ z : Choices L,∑ a : L e,(if z e=some a then P.weight m z else 0)*g a := by
      simp_rw [h]
    _ = ∑ m,∑ a : L e,∑ z : Choices L,(if z e=some a then P.weight m z else 0)*g a :=
      Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _ = ∑ a : L e,∑ m,∑ z : Choices L,(if z e=some a then P.weight m z else 0)*g a :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [← Finset.sum_mul]
      rfl

private theorem chosen_label_mass_dominates (P : LabelLaw L) (m : Matching r) (z : Choices L)
    (e : Edge r) (a : L e) (h : z e=some a) : P.weight m z≤labelMass P e a := by
  classical
  let g := fun (m : Matching r) (z : Choices L)=>if z e=some a then P.weight m z else 0
  have hn (m : Matching r) (z : Choices L) : 0≤g m z := by
    unfold g
    split
    · exact P.nonneg m z
    · exact le_rfl
  calc
    P.weight m z = g m z := by simp [g,h]
    _ ≤ ∑ y,g m y := single_le_sum (fun i _=>hn m i) (mem_univ z)
    _ ≤ ∑ m,∑ y,g m y := single_le_sum (fun j _=>Finset.sum_nonneg (fun i _=>hn j i)) (mem_univ m)
    _ = labelMass P e a := rfl

def labelLog (P : LabelLaw L) (e : Edge r) : Option (L e)→ℝ :=
  labelRead (fun a=>Real.log (labelMass P e a/edgeMass (collapse P) e))

private theorem log_label_kernel (P : LabelLaw L) (m : Matching r) (z : Choices L)
    (hv : realizes m z) (e : Edge r) :
    Real.log (labelKernel P m e (z e))=labelLog P e (z e) := by
  cases hz : z e with
  | none =>
    have hh : used m e=false := by simpa only [hz,Option.isSome_none] using (hv e).symm
    simp [hh,labelKernel,labelLog,labelRead]
  | some a =>
    have hh : used m e=true := by simpa only [hz,Option.isSome_some] using (hv e).symm
    simp [hh,labelKernel,labelLog,labelRead]

private theorem lift_positive_on_fibre (P Q : LabelLaw L) (h : sameLabelMarginals P Q)
    (m : Matching r) (z : Choices L) (hQ : 0<Q.weight m z) :
    0<(collapse P).weight m ∧ realizes m z ∧
    (∀ e,0<labelKernel P m e (z e)) ∧ 0<(liftLabels P).weight m z := by
  classical
  have hcw := same_labels_same_collapsed_weights P Q h
  have hmQ : Q.weight m z≤(collapse Q).weight m :=
    single_le_sum (fun t _=>Q.nonneg m t) (mem_univ z)
  rw [hcw] at hmQ
  have hm := hQ.trans_le hmQ
  have hv : realizes m z := by by_contra hz; exact hQ.ne' (Q.support m z hz)
  have hk (e : Edge r) : 0<labelKernel P m e (z e) := by
    cases hz : z e with
    | none =>
      have hh : used m e=false := by simpa only [hz,Option.isSome_none] using (hv e).symm
      simp [hh,labelKernel]
    | some a =>
      have hh : used m e=true := by simpa only [hz,Option.isSome_some] using (hv e).symm
      have hx : 0<labelMass P e a := by
        rw [← h e a]
        exact hQ.trans_le (chosen_label_mass_dominates Q m z e a hz)
      have hy := hm.trans_le (selected_le_marginal (collapse P) m e hh)
      simpa only [hz,hh,labelKernel,if_true] using div_pos hx hy
  have hprod : 0<density (labelKernel P m) z := Finset.prod_pos (fun e _=>hk e)
  exact ⟨hm,hv,hk,mul_pos hm hprod⟩

def labelCrossEntropy (Q R : LabelLaw L) : ℝ :=
  ∑ m,∑ z,-Q.weight m z*Real.log (R.weight m z)

private theorem labelled_cross_reads (P Q : LabelLaw L) (h : sameLabelMarginals P Q) :
    labelCrossEntropy Q (liftLabels P) = entropy (collapse P)+
      ∑ e,∑ a : L e,-labelMass P e a*Real.log (labelMass P e a/edgeMass (collapse P) e) := by
  classical
  have hcw := same_labels_same_collapsed_weights P Q h
  have hpt (m : Matching r) (z : Choices L) :
      -Q.weight m z*Real.log ((liftLabels P).weight m z) =
      -Q.weight m z*Real.log ((collapse P).weight m)+
        (∑ e,-Q.weight m z*labelLog P e (z e)) := by
    rcases (Q.nonneg m z).eq_or_lt with hz|hz
    · simp [← hz]
    · obtain ⟨hm,hv,hk,_⟩ := lift_positive_on_fibre P Q h m z hz
      change -Q.weight m z*Real.log ((collapse P).weight m*density (labelKernel P m) z)=_
      have hpos : 0<density (labelKernel P m) z := Finset.prod_pos (fun e _=>hk e)
      rw [Real.log_mul hm.ne' hpos.ne',mul_add]
      have hg : Real.log (density (labelKernel P m) z)=∑e,labelLog P e (z e) := by
        unfold density
        rw [Real.log_prod (fun e _=>(hk e).ne')]
        exact Finset.sum_congr rfl (fun e _=>log_label_kernel P m z hv e)
      rw [hg,Finset.mul_sum]
  have rowTerm : (∑ m,∑ z,-Q.weight m z*Real.log ((collapse P).weight m)) =
      entropy (collapse P) := by
    unfold entropy
    apply Finset.sum_congr rfl
    intro m _
    have hh : (∑ z,Q.weight m z)=(collapse P).weight m := congrFun hcw m
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,hh]
    rfl
  have labTerm (e : Edge r) :
      (∑ m,∑ z,-Q.weight m z*labelLog P e (z e)) =
        ∑ a : L e,-labelMass P e a*Real.log (labelMass P e a/edgeMass (collapse P) e) := by
    let g := fun a : L e=> -Real.log (labelMass P e a/edgeMass (collapse P) e)
    calc
      _ = ∑ m,∑ z : Choices L,Q.weight m z*labelRead g (z e) := by
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro z _
        cases hz : z e <;> simp [labelRead,labelLog,g,mul_neg,neg_mul]
      _ = _ := by
        rw [actual_label_expectation Q e g]
        have hh (a : L e) := h e a
        simp only [hh,g,mul_neg,neg_mul]
  have hlabels : (∑ m,∑ z,∑ e,-Q.weight m z*labelLog P e (z e)) =
      ∑ e,∑ a : L e,-labelMass P e a*Real.log (labelMass P e a/edgeMass (collapse P) e) := by
    calc
      _ = ∑ m,∑ e,∑ z,-Q.weight m z*labelLog P e (z e) :=
        Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
      _ = ∑ e,∑ m,∑ z,-Q.weight m z*labelLog P e (z e) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun e _=>labTerm e)
  unfold labelCrossEntropy
  simp_rw [hpt,Finset.sum_add_distrib]
  rw [rowTerm,hlabels]

private theorem label_entropy_tangent {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hs : 0<x→0<y) : f x≤ -x*Real.log y+(y-x) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,hy,f]
  · have hy' := hs h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy' h)
    rw [Real.log_div hy'.ne' h.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog h.le
    simp only [mul_sub,mul_one] at hm
    rw [mul_div_cancel₀ _ h.ne'] at hm
    unfold f Real.negMulLog
    linarith only [hm]

theorem actual_label_lift_maximizes (P Q : LabelLaw L) (h : sameLabelMarginals P Q) :
    labelEntropy Q≤labelEntropy (liftLabels P) := by
  let R := liftLabels P
  have hpos (m : Matching r) (z : Choices L) (ht : 0<Q.weight m z) :
      0<R.weight m z := (lift_positive_on_fibre P Q h m z ht).2.2.2
  have hd : (∑ m,∑ z,(R.weight m z-Q.weight m z))=0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [R.total,Q.total,sub_self]
  have hc : labelEntropy Q≤labelCrossEntropy Q R := by
    calc
      _ ≤ ∑ m,∑ z,(-Q.weight m z*Real.log (R.weight m z)+(R.weight m z-Q.weight m z)) :=
        Finset.sum_le_sum (fun m _=>Finset.sum_le_sum (fun z _=>
          label_entropy_tangent (Q.nonneg m z) (R.nonneg m z) (hpos m z)))
      _ = _ := by
        unfold labelCrossEntropy
        simp only [Finset.sum_add_distrib,hd,add_zero]
  have hr : sameLabelMarginals P R := old_label_marginal_readback P
  have he := (labelled_cross_reads P Q h).trans (labelled_cross_reads P R hr).symm
  exact hc.trans_eq (he.trans (show labelCrossEntropy R R=labelEntropy R from rfl))

theorem actual_label_fibre_max_entropy (P : LabelLaw L) :
    IsGreatest {H : ℝ | ∃ Q : LabelLaw L,sameLabelMarginals P Q ∧ labelEntropy Q=H}
      (labelEntropy (liftLabels P)) := by
  refine ⟨⟨liftLabels P,old_label_marginal_readback P,rfl⟩,?_⟩
  rintro H ⟨Q,hQ,rfl⟩
  exact actual_label_lift_maximizes P Q hQ

theorem original_L9_labelled {r : ℕ} (hr : 1≤r) {L : Edge r→Type*} [∀ e,Fintype (L e)]
    (P : LabelLaw L) :
    ∃ H, IsGreatest {h : ℝ | ∃ Q : LabelLaw L,sameLabelMarginals P Q ∧ labelEntropy Q=h} H ∧
      (∀ v : Node r,labelF P-H≤K0*labelW P v) := by
  exact ⟨labelEntropy (liftLabels P),actual_label_fibre_max_entropy P,
    fun v=>expanded_bound_of_entropy_upper_envelope P hr v le_rfl⟩

theorem original_L9_sharpness {c : ℝ} (hc : c<K0) :
    ∃ P : Law 1, ∃ v : Node 1,0<W P v ∧ c*W P v<D P := by
  obtain ⟨P,_,h⟩ := three_uniform_sharp
  obtain ⟨hW,hD⟩ := h none
  refine ⟨P,none,hW,?_⟩
  rw [hD]
  exact mul_lt_mul_of_pos_right hc hW

#print axioms actual_label_expectation
#print axioms actual_label_lift_maximizes
#print axioms actual_label_fibre_max_entropy
#print axioms original_L9_labelled
#print axioms original_L9_sharpness
end
end MFS.OddWheelLabelled
