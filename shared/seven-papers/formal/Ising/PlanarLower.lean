import Ising.Planar
import Ising.Magnetization

namespace Ising

open Finset
open scoped BigOperators

theorem critical_torus_magnetization_lower (n : ℕ) [NeZero n]
    {c : ℝ} (hc : 0 < c)
    (hχ : ∀ i : Torus n, c * (n : ℝ) ^ (7/4 : ℝ) ≤ rowSusceptibility (criticalTorus n) i)
    (k : ℕ) (hk : 0 < k) (hkN : k ≤ Fintype.card (Torus n)) :
    ∃ U : Finset (Torus n), U.card = k ∧
      c / (c + (n : ℝ) ^ (1/4 : ℝ) / k) ≤ clue (zeroLaw (criticalTorus n)) magnetization U := by
  let J := criticalTorus n
  let v := variance (zeroLaw J) magnetization
  let E := (Fintype.card (Torus n) : ℝ)^2/k
  let w := (n : ℝ) ^ (15/4 : ℝ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hN : (Fintype.card (Torus n) : ℝ) = (n : ℝ)^2 := by
    simp [Torus, Fintype.card_prod, ZMod.card, pow_two]
  have hw : 0 < w := Real.rpow_pos_of_pos hn _
  have hwEq : (n : ℝ)^2 * (n : ℝ) ^ (7/4 : ℝ) = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn]
    congr 1
    norm_num
  have hv : c*w ≤ v := by
    unfold v
    rw [magnetization_variance_rows]
    change c*w ≤ ∑ i, rowSusceptibility J i
    have he : c*w = ∑ _ : Torus n, c * (n : ℝ) ^ (7/4 : ℝ) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, hN, ← hwEq]
      ring
    rw [he]
    exact sum_le_sum fun i _ ↦ hχ i
  have hE : 0 ≤ E := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨U, hU, hval⟩ := exists_magnetization_mask J k hk hkN ((mul_pos hc hw).trans_le hv)
  refine ⟨U, hU, le_trans ?_ hval⟩
  change c / (c + (n:ℝ)^(1/4:ℝ)/k) ≤ v/(v+E)
  have he : E = w * ((n:ℝ)^(1/4:ℝ)/k) := by
    have he' : w * (n:ℝ)^(1/4:ℝ) = ((n:ℝ)^2)^2 := by
      dsimp [w]
      rw [← Real.rpow_add hn, ← pow_mul, ← Real.rpow_natCast]
      congr 1
      norm_num
    unfold E
    rw [hN, ← mul_div_assoc, he']
  have hden : 0 < c + (n : ℝ) ^ (1/4 : ℝ) / k :=
    add_pos_of_pos_of_nonneg hc (div_nonneg (Real.rpow_nonneg hn.le _) (Nat.cast_nonneg _))
  calc
    _ = (c*w)/(c*w+E) := by rw [he]; field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos hc hw) hE)
        (add_pos_of_pos_of_nonneg ((mul_pos hc hw).trans_le hv) hE)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hv) hE]

end Ising
