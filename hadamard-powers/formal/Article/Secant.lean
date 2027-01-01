import Article.Residual

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

open Polynomial
/-- The divided difference at two input slots, with the derivative
    when they carry the same value. -/
def sec (z w : ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  if z=w then (readAt z).comp derivative else (z-w)⁻¹ • (readAt z - readAt w)

theorem sec_prod (p r : ℂ[X]) : sec z w (p*r) = sec z w p * r.eval w + p.eval z * sec z w r := by
  unfold sec
  split
  next h => subst w;simp [derivative_mul]
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,read_eval,smul_eq_mul,eval_mul]
  ring

@[simp] theorem sec_one (z w : ℂ) : sec z w 1=0 := by
  unfold sec;split <;> simp

@[simp] theorem sec_X (z w : ℂ) : sec z w X=1 := by
  unfold sec;split
  · simp
  next h => simp [sub_ne_zero.mpr h]

theorem sec_root [Fintype I] (v : I→ℂ) (i j) (a : i≠j) :
    sec (v i) (v j) (poly v) = 0 := by
  rw [poly,←mul_prod_erase _ _ (mem_univ i),sec_prod]
  have q : (∏ t∈univ.erase i, (X-C (v t))).eval (v j)=0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨a.symm,mem_univ j⟩) (by simp)
  simp [q]

theorem sec_next (z w : ℂ) (k : ℕ) :
    sec z w (X^(k+1)) = sec z w (X^k)*w+z^k := by rw [pow_succ,sec_prod];simp

theorem sec_bound (a : On z) (b : On w) (n : ℕ) :
    ‖sec z w (X^n)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sec_next,Nat.cast_succ]
    exact (norm_add_le _ _).trans (by rw [norm_mul,b.norm,(a.pow _).norm,mul_one];linarith)

theorem sec_error (a : On z) (b : On w) (k : ℕ) :
    ‖sec z w (X^k)*w - k*w^k‖ ≤ (k:ℝ)^2*‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sec_next,Nat.cast_succ,
      show (sec z w (X^k)*w+z^k)*w-((k:ℂ)+1)*w^(k+1) =
        (sec z w (X^k)*w-k*w^k+(z^k-w^k))*w by ring,
      norm_mul,b.norm,mul_one,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have d := a.diff b k
    have h : 0 ≤ (k:ℝ)*‖z-w‖ := by positivity
    linarith [norm_nonneg (z-w)]

theorem sec_large (a : On z) (b : On w) (d : q*‖z-w‖ ≤ 1/2) :
    (q:ℝ)/2 ≤ ‖sec z w (X^q)‖ := by
  have k := norm_sub_norm_le ((q:ℂ)*w^q) (sec z w (X^q)*w)
  rw [norm_sub_rev ((q:ℂ)*w^q),norm_mul,Complex.norm_natCast,(b.pow _).norm,
    norm_mul,b.norm] at k
  linarith [sec_error a b q,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) q)]

/-- Two distinct slots, including an exact repeated root, cannot be
    close when the two target values are separated. -/
theorem pair_gap [Fintype I] {v : I→ℂ} (h : 0<q) (n : Fintype.card I=2*q)
    (u : UnitVec v) (one : ∃ i,v i=1) {i j} (a : i≠j)
    (d : q*‖v i-v j‖ ≤ 1/2) :
    ‖v i^q + v j^q - (1+product v)‖ ≤ 12*cost v (q-1) := by
  let L := sec (v i) (v j)
  have k := remainder2 h n u one L (sec_root v i j a) (r:=3*q) (by
    intro l hl
    refine (norm_sub_le _ _).trans ?_
    have m : (l:ℝ) ≤ 2*q := by exact_mod_cast hl
    unfold L;linarith [sec_bound (u i) (u j) l,sec_bound (u i) (u j) q])
  have m : L (X^(2*q)) - L (X^q) + product v*(L 1-L (X^q)) =
      L (X^q)*(v i^q + v j^q - (1+product v)) := by
    unfold L;rw [two_mul,pow_add,sec_prod,sec_one,eval_pow,eval_X,eval_pow,eval_X];ring
  rw [m,norm_mul] at k
  have t := mul_le_mul_of_nonneg_right (sec_large (u i) (u j) d)
    (norm_nonneg (v i^q + v j^q - (1+product v)))
  unfold L at k
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<q by positivity)
  linarith

end
end PhasePowers
