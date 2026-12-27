import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Width.OddCycle

noncomputable def tau (m : ℕ) : ℝ :=
  (m : ℝ) * Real.cos (Real.pi / m) / (1 + Real.cos (Real.pi / m))

noncomputable def conjugate (m : ℕ) : ℝ :=
  -((m : ℝ) * Real.cos (2 * Real.pi / m) / (1 - Real.cos (2 * Real.pi / m)))

theorem first_cos_pos {m : ℕ} (hm : 7 ≤ m) : 0 < Real.cos (Real.pi / m) := by
  have hmR : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hmpos : (0 : ℝ) < m := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have h : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hmpos
    linarith [Real.pi_pos]
  · apply (div_lt_iff₀ hmpos).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hmR)]

theorem second_cos_bounds {m : ℕ} (hm : 7 ≤ m) :
    1 / 2 < Real.cos (2 * Real.pi / m) ∧ Real.cos (2 * Real.pi / m) < 1 := by
  have hmR : (6 : ℝ) < m := by exact_mod_cast (show 6 < m by omega)
  have hmpos : (0 : ℝ) < m := by linarith
  have hx : 0 < 2 * Real.pi / (m : ℝ) := div_pos (by positivity) hmpos
  have hy : 2 * Real.pi / (m : ℝ) < Real.pi / 3 := by
    apply (div_lt_iff₀ hmpos).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hmR)]
  have hz : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  constructor
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hx.le hz hy
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hy.le.trans hz) hx

theorem tau_pos {m : ℕ} (hm : 7 ≤ m) : 0 < tau m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc := first_cos_pos hm
  unfold tau
  positivity

theorem tau_lt_order {m : ℕ} (hm : 7 ≤ m) : tau m < m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc := first_cos_pos hm
  unfold tau
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith

theorem order_lt_conjugate_norm {m : ℕ} (hm : 7 ≤ m) : (m : ℝ) < ‖(conjugate m : ℂ)‖ := by
  obtain ⟨hhalf, hone⟩ := second_cos_bounds hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 < Real.cos (2 * Real.pi / (m : ℝ)) := by linarith
  have hden : 0 < 1 - Real.cos (2 * Real.pi / (m : ℝ)) := sub_pos.mpr hone
  rw [Complex.norm_real, Real.norm_eq_abs, conjugate, abs_neg, abs_of_pos (div_pos (mul_pos hmpos hc) hden)]
  apply (lt_div_iff₀ hden).mpr
  nlinarith [mul_pos hmpos (sub_pos.mpr hhalf)]

private theorem exponent_coprime {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) : (m - 2).Coprime (2 * m) := by
  have ho : Odd (m - 2) := by
    rw [Nat.odd_iff] at hodd ⊢
    omega
  rw [show 2 * m = 4 + 2 * (m - 2) by omega, Nat.coprime_add_mul_right_right]
  simpa using ho.coprime_two_right.pow_right 2

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem original_root {m : ℕ} (hm : 7 ≤ m) :
    IsPrimitiveRoot (phase (Real.pi / m)) (2 * m) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have harg : ((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I / ((2 * m : ℕ) : ℂ) := by
    push_cast
    field_simp [hmC]
  rw [phase, harg]
  exact Complex.isPrimitiveRoot_exp (2 * m) (by omega)

theorem conjugate_root {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    IsPrimitiveRoot (phase (Real.pi - 2 * Real.pi / m)) (2 * m) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have harg : ((Real.pi - 2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * (((m - 2 : ℕ) : ℂ) / ((2 * m : ℕ) : ℂ)) := by
    push_cast [Nat.cast_sub (show 2 ≤ m by omega)]
    field_simp [hmC]
  rw [phase, harg]
  exact Complex.isPrimitiveRoot_exp_of_coprime (m - 2) (2 * m) (by omega) (exponent_coprime hm hodd)

#print axioms order_lt_conjugate_norm
#print axioms conjugate_root

end Width.OddCycle
