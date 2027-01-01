import Article.Newton

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

def harmonic (n : ℕ) : ℝ := ∑ j∈range n,1/((j:ℝ)+1)
def cost (v : I→ℂ) (n : ℕ) : ℝ := ∑ j∈range n,‖coef v (j+1)‖

theorem start (v : I→ℂ) (n) :
    ∑ j∈range (n+1),‖coef v j‖ = cost v n + 1 := by
  rw [sum_range_succ'];simp [cost]

theorem Moment.point (m : Moment q ε v) (b : 0≤ε) (u : ε≤1)
    {n} (a : n+1<q) : ‖coef v (n+1)‖ ≤ ε := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have k := m.recursion a
    have s : ∑ j∈range (n+1),‖coef v j‖ ≤ ∑ _j∈range (n+1),(1:ℝ) := by
      apply sum_le_sum
      rintro (_|j) h
      · simp
      have r := mem_range.mp h
      exact (ih j (by omega) (by omega)).trans u
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at s
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<↑(n+1) by positivity)
    exact k.trans ((mul_le_mul_of_nonneg_left s b).trans_eq (mul_comm _ _))

theorem Moment.flat (m : Moment q ε v) (b : 0≤ε) (u : ε≤1) :
    cost v (q-1) ≤ ((q-1:ℕ):ℝ) * ε := by
  have h := sum_le_sum (s:=range (q-1)) (f:=fun i => ‖coef v (i+1)‖) (g:=fun _ => ε)
    (fun i hi => m.point b u (by have := mem_range.mp hi;omega))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  exact h

theorem cost_pos (v : I→ℂ) (n) : 0≤cost v n := sum_nonneg fun _ _ => norm_nonneg _

theorem Moment.cumulative (m : Moment q ε v) {n} (a : n<q) :
    cost v n + 1 ≤ Real.exp (harmonic n * ε) := by
  induction n with
  | zero => simp [cost,harmonic]
  | succ n ih =>
    have r := m.recursion a
    rw [start,Nat.cast_succ] at r
    have l : ‖coef v (n+1)‖ ≤ ε/(n+1:ℝ)*(cost v n+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact r
    have h : harmonic (n+1)*ε=harmonic n*ε+ε/(n+1:ℝ) := by
      rw [harmonic,sum_range_succ,harmonic];ring
    have t : cost v (n+1)=cost v n+‖coef v (n+1)‖ := sum_range_succ _ _
    rw [h,t,Real.exp_add]
    have g := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/(n+1:ℝ)))
      (show 0≤cost v n+1 by linarith [cost_pos v n])
    have k := mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos (ε/(n+1:ℝ))).le
    linarith

end
end PhasePowers
