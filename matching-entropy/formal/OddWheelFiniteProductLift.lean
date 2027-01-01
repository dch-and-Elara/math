import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Finite dependent label product for the manuscript's parallel-class
collapse. Distinct labels at each selected edge are genuine coordinates.
Zeros are handled as zero mass; no logarithm of a positive-sort surrogate. -/
namespace MFS.OddWheelFiniteProductLift
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {T : I→Type*} [∀ i,Fintype (T i)]

def density (K : ∀ i,T i→ℝ) (x : ∀ i,T i) : ℝ := ∏ i,K i (x i)

omit [DecidableEq I] [∀ i,Fintype (T i)] in
theorem product_nonneg (K : ∀ i,T i→ℝ) (hn : ∀ i a,0≤K i a) (x : ∀ i,T i) :
    0≤density K x := Finset.prod_nonneg (fun i _=>hn i _)

theorem product_total (K : ∀ i,T i→ℝ) (ht : ∀ i,∑ a,K i a=1) :
    (∑ x : ∀ i,T i,density K x)=1 := by
  classical
  unfold density
  rw [← Fintype.prod_sum, show (∏ i,∑ a,K i a)=∏ _i : I,(1:ℝ)
    from Finset.prod_congr rfl (fun i _=>ht i)]
  simp

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (T i)] in
def pin (K : ∀ i,T i→ℝ) (i : I) (a : T i) (j : I) (b : T j) : ℝ := by
  classical
  exact if h : j=i then (if cast (congrArg T h) b=a then K j b else 0) else K j b

theorem product_marginal [∀ i,DecidableEq (T i)] (K : ∀ i,T i→ℝ) (ht : ∀ i,∑ a,K i a=1) (i : I) (a : T i) :
    (∑ x : ∀ j,T j, if x i=a then density K x else 0)=K i a := by
  classical
  have hpt (x : ∀ j,T j) : density (pin K i a) x=if x i=a then density K x else 0 := by
    by_cases h : x i=a
    · rw [if_pos h]
      unfold density
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp [pin,h]
      · simp [pin,hj]
    · rw [if_neg h]
      unfold density
      exact Finset.prod_eq_zero (mem_univ i) (by simp [pin,h])
  calc
    _ = ∑ x : ∀ j,T j,density (pin K i a) x :=
      Finset.sum_congr rfl (fun x _=>(hpt x).symm)
    _ = ∏ j,∑ b,pin K i a j b := (Fintype.prod_sum _).symm
    _ = ∑ b,pin K i a i b := by
      apply Finset.prod_eq_single_of_mem i (mem_univ i)
      intro j _ hj
      simp [pin,hj,ht]
    _ = pin K i a i a := by
      apply Finset.sum_eq_single a
      · intro j _ hj
        simp [pin,hj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ a))
    _ = K i a := by simp [pin]

theorem product_expect_read (K : ∀ i,T i→ℝ) (ht : ∀ i,∑ a,K i a=1) (i : I) (g : T i→ℝ) :
    (∑ x : ∀ j,T j,density K x*g (x i))=∑ a,K i a*g a := by
  classical
  calc
    _ = ∑ x : ∀ j,T j,∑ a : T i,(if x i=a then density K x else 0)*g a := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ a : T i, if x i=a then density K x*g a else 0 := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : x i=a <;> simp [h]
    _ = ∑ a : T i,∑ x : ∀ j,T j,(if x i=a then density K x else 0)*g a := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul,product_marginal K ht i a]

theorem product_entropy (K : ∀ i,T i→ℝ) (ht : ∀ i,∑ a,K i a=1) :
    (∑ x : ∀ j,T j,Real.negMulLog (density K x))=
      ∑ j,∑ a,Real.negMulLog (K j a) := by
  classical
  have hpt (x : ∀ j,T j) : Real.negMulLog (density K x)=
      ∑ j,density K x*(-Real.log (K j (x j))) := by
    by_cases h : ∀ j,K j (x j)≠0
    · have hl : Real.log (density K x)=∑ j,Real.log (K j (x j)) :=
        Real.log_prod (fun j _=>h j)
      rw [Real.negMulLog,hl,← Finset.mul_sum,Finset.sum_neg_distrib]
      ring
    · push Not at h
      obtain ⟨j,hj⟩ := h
      have hz : density K x=0 := Finset.prod_eq_zero (mem_univ j) hj
      simp [hz]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [product_expect_read K ht j (fun a=> -Real.log (K j a))]
  apply Finset.sum_congr rfl
  intro a _
  simp [Real.negMulLog,neg_mul,mul_neg]

theorem scaled_product_entropy (K : ∀ i,T i→ℝ) (ht : ∀ i,∑ a,K i a=1) (w : ℝ) :
    (∑ x : ∀ j,T j,Real.negMulLog (w*density K x)) =
      Real.negMulLog w+w*(∑ j,∑ a,Real.negMulLog (K j a)) := by
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,product_total K ht,
    one_mul,product_entropy K ht]

#print axioms product_total
#print axioms product_marginal
#print axioms product_entropy
#print axioms scaled_product_entropy
end
end MFS.OddWheelFiniteProductLift
