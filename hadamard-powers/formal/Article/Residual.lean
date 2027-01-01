import Article.RootPoly

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

open Polynomial
theorem remainder2 (h : 0<q) (n : Fintype.card I=2*q) (u : UnitVec v)
    (one : ∃ i,v i=1)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (p : L (poly v)=0)
    {r : ℝ} (g : ∀ j≤2*q,‖L (X^j)-L (X^q)‖≤r) :
    ‖L (X^(2*q)) - L (X^q) + product v * (L 1 - L (X^q))‖ ≤
       2*cost v (q-1)*r := by
  let M := L - L (X^q) • readAt 1
  have a (k : ℕ) : M (X^k)=L (X^k)-L (X^q) := by simp [M]
  have b : M (poly v)=0 := by
    obtain ⟨i,w⟩ := one
    have e := eval_zero (v:=v) i
    rw [w] at e
    simp [M,p,e]
  have z : coef v (2*q)=product v := by
    have j : (-1:ℂ)^(2*q)=1 := by rw [pow_mul];norm_num
    rw [coef,j,one_mul,←n,es_last]
  let f := fun k => coef v k*M (X^(2*q-k))
  have e : ∑ i∈range (2*q+1),f i=0 := by
    have t := expansion v M
    rw [n,b] at t
    exact t.symm
  rw [split_twice q h] at e
  have m : f 0 + f (2*q) + f q = L (X^(2*q))-L (X^q)+product v*(L 1-L (X^q)) := by
    unfold f;rw [a,a,a,coef_zero,z,Nat.sub_zero,Nat.sub_self,pow_zero,show 2*q-q=q by omega]
    ring
  rw [←m]
  have t : ‖∑ j∈range (q-1),f (j+1)‖ ≤ cost v (q-1)*r := by
    refine (norm_sum_le _ _).trans ?_
    rw [cost,sum_mul]
    apply sum_le_sum
    intro i _
    unfold f;rw [norm_mul,a]
    exact mul_le_mul_of_nonneg_left (g _ (by omega)) (norm_nonneg _)
  have p : ‖∑ j∈range (q-1),f (2*q-(j+1))‖ ≤ cost v (q-1)*r := by
    refine (norm_sum_le _ _).trans ?_
    rw [cost,sum_mul]
    apply sum_le_sum
    intro i hi
    have j := mem_range.mp hi
    have c := complementary u (n:=i+1) (by omega)
    rw [n] at c
    unfold f;rw [norm_mul,a,c]
    exact mul_le_mul_of_nonneg_left (g _ (by omega)) (norm_nonneg _)
  rw [add_assoc] at e
  rw [eq_neg_of_add_eq_zero_left e,norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

theorem remainder1 (h : 0<q) (n : Fintype.card I=q) (u : UnitVec v)
    (one : ∃ i,v i=1) (i : I) : ‖v i^q-1‖≤2*cost v (q-1) := by
  let M := readAt (v i)-readAt 1
  have a (k : ℕ) : M (X^k)=v i^k-1 := by simp [M]
  have b : M (poly v)=0 := by
    obtain ⟨j,w⟩ := one
    have e := eval_zero (v:=v) j
    rw [w] at e
    simp [M,eval_zero,e]
  have t := expansion v M
  rw [n,b,range_tails q h] at t
  simp only [coef_zero,Nat.sub_zero,a,one_mul,Nat.sub_self,pow_zero,show M 1 = 0 by simp [M],mul_zero,add_zero] at t
  rw [eq_neg_of_add_eq_zero_left t.symm,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  rw [cost,Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (((u i).pow _).range On.one) (norm_nonneg _)

theorem polygon (h : 0<q) (n : Fintype.card I=2*q) (u : UnitVec v)
    (one : ∃ i,v i=1) (i : I) :
    ‖v i^q-1‖*‖v i^q-product v‖ ≤ 4*cost v (q-1) := by
  have a := remainder2 h n u one (readAt (v i)) (by rw [read_eval,eval_zero])
    (r:=2) (fun j _ => by simp only [read_eval,eval_pow,eval_X];exact ((u i).pow _).range ((u i).pow _))
  simp only [read_eval,eval_pow,eval_X,eval_one] at a
  rw [←norm_mul,show (v i^q-1)*(v i^q-product v)=
    v i^(2*q)-v i^q+product v*(1-v i^q) by rw [mul_comm 2 q,pow_mul];ring]
  exact a.trans (by linarith)

end
end PhasePowers
