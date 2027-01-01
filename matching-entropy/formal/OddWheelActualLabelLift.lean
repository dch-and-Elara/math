import OddWheelActualLabelledLaw
import OddWheelFiniteProductLift

/-! Construct the genuine conditionally independent labels on the chosen
edges of each actual collapsed matching. The original labels and their
marginals are not enlarged or collapsed away. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open MFS.OddWheelCurvature MFS.OddWheelFiniteProductLift
open Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {L : Edge r→Type*} [∀ e,Fintype (L e)]

def labelKernel (P : LabelLaw L) (m : Matching r) (e : Edge r) : Option (L e)→ℝ
  | none => if used m e=true then 0 else 1
  | some a => if used m e=true then labelMass P e a/edgeMass (collapse P) e else 0

theorem label_kernel_nonneg (P : LabelLaw L) (m : Matching r) (e : Edge r) (z : Option (L e)) :
    0≤labelKernel P m e z := by
  cases z with
  | none =>
    change 0≤(if used m e=true then (0:ℝ) else 1)
    split <;> norm_num
  | some a =>
    change 0≤(if used m e=true then labelMass P e a/edgeMass (collapse P) e else 0)
    split
    · exact div_nonneg (label_mass_nonneg P e a) (collapse_edge_nonneg P e)
    · exact le_rfl

theorem label_kernel_total (P : LabelLaw L) (m : Matching r)
    (hp : 0<(collapse P).weight m) (e : Edge r) :
    (∑ z : Option (L e),labelKernel P m e z)=1 := by
  classical
  rw [Fintype.sum_option]
  by_cases h : used m e=true
  · have hy : 0<edgeMass (collapse P) e := hp.trans_le (selected_le_marginal (collapse P) m e h)
    simp only [labelKernel,h,if_true,zero_add,← Finset.sum_div]
    rw [actual_label_total,div_self hy.ne']
  · simp [labelKernel,h]

def liftedWeight (P : LabelLaw L) (m : Matching r) (z : Choices L) : ℝ :=
  (collapse P).weight m*density (labelKernel P m) z

theorem lift_reads_collapsed_weight (P : LabelLaw L) (m : Matching r) :
    (∑ z,liftedWeight P m z)=(collapse P).weight m := by
  classical
  rcases ((collapse P).nonneg m).eq_or_lt with h|h
  · simp [liftedWeight,← h]
  · unfold liftedWeight
    rw [← Finset.mul_sum,product_total (labelKernel P m) (label_kernel_total P m h),mul_one]

theorem lifted_support (P : LabelLaw L) (m : Matching r) (z : Choices L) (h : ¬realizes m z) :
    liftedWeight P m z=0 := by
  classical
  unfold realizes at h
  push Not at h
  obtain ⟨e,he⟩ := h
  have hz : labelKernel P m e (z e)=0 := by
    cases h₁ : z e <;> cases h₂ : used m e <;> simp_all [labelKernel]
  have hd : density (labelKernel P m) z=0 := Finset.prod_eq_zero (mem_univ e) hz
  simp [liftedWeight,hd]

def liftLabels (P : LabelLaw L) : LabelLaw L where
  weight := liftedWeight P
  nonneg m z := mul_nonneg ((collapse P).nonneg m)
    (product_nonneg (labelKernel P m) (label_kernel_nonneg P m) z)
  total := by
    simp_rw [lift_reads_collapsed_weight]
    exact (collapse P).total
  support := lifted_support P

theorem old_label_marginal_readback (P : LabelLaw L) (e : Edge r) (a : L e) :
    labelMass (liftLabels P) e a=labelMass P e a := by
  classical
  have hrow (m : Matching r) :
      (∑ z : Choices L,if z e=some a then liftedWeight P m z else 0)=
        (collapse P).weight m*labelKernel P m e (some a) := by
    rcases ((collapse P).nonneg m).eq_or_lt with h|h
    · simp [liftedWeight,← h]
    · calc
        _ = (collapse P).weight m*(∑ z : Choices L,
            if z e=some a then density (labelKernel P m) z else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : z e=some a <;> simp [liftedWeight,hz]
        _ = _ := by rw [product_marginal (labelKernel P m) (label_kernel_total P m h)]
  have hs (m : Matching r) : (collapse P).weight m*labelKernel P m e (some a)=
      (if used m e=true then (collapse P).weight m else 0)*
        (labelMass P e a/edgeMass (collapse P) e) := by
    by_cases h : used m e=true <;> simp [labelKernel,h]
  change (∑ m,∑ z : Choices L,if z e=some a then liftedWeight P m z else 0)=labelMass P e a
  simp_rw [hrow,hs]
  rw [← Finset.sum_mul,← actual_selected_mass]
  by_cases h : edgeMass (collapse P) e=0
  · have hm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _=>label_mass_nonneg P e j)).mp ((actual_label_total P e).trans h)
    have hzero := hm a (Finset.mem_univ a)
    simp [h,hzero]
  · exact mul_div_cancel₀ _ h

theorem lift_same_collapsed_law (P : LabelLaw L) : (collapse (liftLabels P)).weight=(collapse P).weight :=
  funext (lift_reads_collapsed_weight P)

def conditionalLabelEntropy (P : LabelLaw L) (e : Edge r) : ℝ :=
  ∑ a : L e,f (labelMass P e a/edgeMass (collapse P) e)

private theorem label_kernel_entropy (P : LabelLaw L) (m : Matching r) (e : Edge r) :
    (∑ z : Option (L e),f (labelKernel P m e z))=
      if used m e=true then conditionalLabelEntropy P e else 0 := by
  rw [Fintype.sum_option]
  by_cases h : used m e=true <;> simp [h,labelKernel,conditionalLabelEntropy,f]

theorem lift_row_entropy (P : LabelLaw L) (m : Matching r) :
    (∑ z,f (liftedWeight P m z))=f ((collapse P).weight m)+
      (collapse P).weight m*(∑ e,if used m e=true then conditionalLabelEntropy P e else 0) := by
  classical
  rcases ((collapse P).nonneg m).eq_or_lt with h|h
  · simp [liftedWeight,← h,f]
  · have hp := scaled_product_entropy (labelKernel P m) (label_kernel_total P m h) ((collapse P).weight m)
    change (∑ z,f (liftedWeight P m z))=f ((collapse P).weight m)+
      (collapse P).weight m*(∑ e,∑ z : Option (L e),f (labelKernel P m e z)) at hp
    simp_rw [label_kernel_entropy] at hp
    exact hp

theorem actual_lift_entropy (P : LabelLaw L) :
    labelEntropy (liftLabels P)=spokeEntropy (collapse P)+
      ∑ e,edgeMass (collapse P) e*conditionalLabelEntropy P e := by
  classical
  change (∑ m,∑ z,f (liftedWeight P m z))=_
  simp_rw [lift_row_entropy P,Finset.sum_add_distrib]
  have hc : (∑ m,f ((collapse P).weight m))=spokeEntropy (collapse P) := entropy_is_spoke _
  rw [hc]
  congr 1
  calc
    _ = ∑ m,∑ e,(if used m e=true then (collapse P).weight m else 0)*conditionalLabelEntropy P e := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : used m e=true <;> simp [h]
    _ = ∑ e,∑ m,(if used m e=true then (collapse P).weight m else 0)*conditionalLabelEntropy P e :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_mul,← actual_selected_mass]

theorem label_F_balance (P : LabelLaw L) :
    labelF P=F (collapse P)+∑ e,edgeMass (collapse P) e*conditionalLabelEntropy P e := by
  unfold labelF F
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let y := edgeMass (collapse P) e
  let x := labelMass P e
  have hx : ∑a,x a=y := actual_label_total P e
  by_cases h : y=0
  · have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun a _=>label_mass_nonneg P e a)).mp (hx.trans h)
    have hall (a : L e) : x a=0 := hk a (Finset.mem_univ a)
    change (∑a,f (x a))=f y+y*conditionalLabelEntropy P e
    simp [h,hall,f]
  · change (∑a,f (x a))=f y+y*∑a,f (x a/y)
    have hh (a : L e) : f (x a)=y*f (x a/y)+(x a/y)*f y := by
      have he := Real.negMulLog_mul (x a/y) y
      rw [div_mul_cancel₀ _ h] at he
      exact he
    simp_rw [hh,Finset.sum_add_distrib]
    rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div,hx,div_self h,one_mul,add_comm]

theorem lift_exact_deficit (P : LabelLaw L) :
    labelF P-labelEntropy (liftLabels P)=D (collapse P) := by
  rw [label_F_balance,actual_lift_entropy,D]
  ring

/-- The actual lifted labelled law with the original marginal, not a
hypothetical value for the maximum. -/
theorem expanded_bound_of_entropy_upper_envelope (P : LabelLaw L) (hr : 1≤r) (v : Node r)
    {H : ℝ} (hH : labelEntropy (liftLabels P)≤H) : labelF P-H≤K0*labelW P v := by
  have h := actual_simple_wheels_all_roots hr (collapse P) v
  have hD := lift_exact_deficit P
  have hW := actual_label_W_dominates P v
  have hK : 0≤K0 := by linarith only [K0_bounds.1]
  exact (show labelF P-H≤D (collapse P) by linarith only [hH,hD]).trans
    (h.trans (mul_le_mul_of_nonneg_left hW hK))

#print axioms old_label_marginal_readback
#print axioms lift_same_collapsed_law
#print axioms actual_lift_entropy
#print axioms label_F_balance
#print axioms lift_exact_deficit
#print axioms expanded_bound_of_entropy_upper_envelope
end
end MFS.OddWheelLabelled
