import Width.BlockTheta
import OddCycle.Cyclotomic
import OddCycle.Trigonometry

namespace Width.OddCycle

open Polynomial

private theorem halfTrace_phase (x : ℝ) :
    halfTrace (phase x) = (Real.cos x : ℂ) := by
  rw [halfTrace, phase, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]

private theorem original_value (m : ℕ) :
    rootValue m (phase (Real.pi / m)) = (tau m : ℂ) := by
  rw [rootValue, halfTrace_phase, tau]
  push_cast
  rfl

private theorem conjugate_value (m : ℕ) :
    rootValue m (phase (Real.pi - 2 * Real.pi / m)) = (conjugate m : ℂ) := by
  rw [rootValue, halfTrace_phase, Real.cos_pi_sub, conjugate]
  push_cast
  simp [sub_eq_add_neg, mul_neg, neg_div]

/-- The explicit real witness from the manuscript, with the integer
polynomial transport property required by `Width.ConjugateAbove`. -/
theorem explicit_conjugate {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    tau m < ‖(conjugate m : ℂ)‖ ∧ ∀ p : ℤ[X],
      p.eval₂ (Int.castRingHom ℝ) (tau m) = 0 →
        p.eval₂ (Int.castRingHom ℂ) (conjugate m : ℂ) = 0 := by
  refine ⟨(tau_lt_order hm).trans (order_lt_conjugate_norm hm), fun p hp => ?_⟩
  rw [← conjugate_value]
  apply transport_rootValue (show 0 < 2 * m by omega) (original_root hm) (conjugate_root hm hodd)
  rw [original_value]
  have h := congrArg Complex.ofRealHom hp
  rw [map_eval_int, map_zero] at h
  exact h

/-- The arithmetic conjugate hypothesis for the odd-cycle Lovász value. -/
theorem conjugateAbove {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    Width.ConjugateAbove ((m : ℝ) * Real.cos (Real.pi / m) / (1 + Real.cos (Real.pi / m))) :=
  ⟨(conjugate m : ℂ), explicit_conjugate hm hodd⟩

#print axioms explicit_conjugate
#print axioms conjugateAbove

end Width.OddCycle
