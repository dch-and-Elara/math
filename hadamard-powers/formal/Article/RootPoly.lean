import Article.Budget

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

open Polynomial
def poly (v : I→ℂ) : ℂ[X] := ∏ i,(X - C (v i))

theorem eval_zero {v : I→ℂ} (i : I) : (poly v).eval (v i) = 0 := by
  rw [poly,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem expansion (v : I→ℂ) (L : ℂ[X] →ₗ[ℂ] ℂ) :
    L (poly v) = ∑ j∈range (Fintype.card I+1),coef v j * L (X^(Fintype.card I-j)) := by
  rw [poly,prod_sub,sum_powerset,card_univ,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coef,es,Finset.mul_sum,sum_mul,map_sum]
  refine sum_congr rfl fun s hs => ?_
  have h := (mem_powersetCard.mp hs).2
  rw [prod_const,card_sdiff_of_subset (subset_univ _),card_univ,h,←map_prod]
  have u : (-1:ℂ[X])^j * X^(Fintype.card I-j) * C (∏ i∈s,v i) =
      ((-1:ℂ)^j * ∏ i∈s,v i) • (X^(Fintype.card I-j):ℂ[X]) := by
    rw [Polynomial.smul_eq_C_mul,map_mul,map_pow,map_neg,map_one]
    ring
  rw [u,map_smul,smul_eq_mul]

theorem range_tails (q : ℕ) (a : 0<q) {R : Type} [AddCommMonoid R] (f : ℕ→R) :
    ∑ j∈range (q+1),f j=f 0+f q+∑ j∈range (q-1),f (j+1) := by
  rw [sum_range_succ]
  have t : ∑ j∈range q,f j = ∑ j∈range (q-1),f (j+1)+f 0 := by
    simpa [Nat.sub_add_cancel a] using sum_range_succ' f (q-1)
  rw [t];ac_rfl

theorem split_twice (q : ℕ) (a : 0<q) {R : Type} [AddCommMonoid R] (f : ℕ→R) :
    ∑ j∈range (2*q+1),f j = f 0+f (2*q)+f q+
    (∑ j∈range (q-1),f (j+1))+(∑ j∈range (q-1),f (2*q-(j+1))) := by
  rw [show 2*q+1=q+1+q by omega,sum_range_add,range_tails q a]
  have b : ∑ j∈range q,f (q+1+j) = f (2*q)+∑ j∈range (q-1),f (2*q-(j+1)) := by
    rw [←sum_range_reflect (fun j => f (q+1+j)) q]
    have e : ∑ j∈range q,f (q+1+(q-1-j)) = ∑ j∈range q,f (2*q-j) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      congr 1;omega
    rw [e]
    have h := sum_range_succ' (fun j => f (2*q-j)) (q-1)
    rw [Nat.sub_add_cancel a,Nat.sub_zero] at h
    exact h.trans (add_comm _ _)
  rw [b];ac_rfl

def readAt (z : ℂ) : ℂ[X] →ₗ[ℂ] ℂ := (aeval z).toLinearMap
@[simp] theorem read_eval (z : ℂ) (f : ℂ[X]) : readAt z f=f.eval z := by simp [readAt]

end
end PhasePowers
