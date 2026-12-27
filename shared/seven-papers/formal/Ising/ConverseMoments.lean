import Ising.Upper
import Ising.Moments

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1400000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero-field Lebowitz four-spin inequality. This form includes repeated sites. -/
def Lebowitz (J : Interaction V) : Prop :=
  ∀ i j k l : V, (zeroLaw J).mean (fun s ↦
    spin (s.val i) * spin (s.val j) * spin (s.val k) * spin (s.val l)) ≤
      corr J i j * corr J k l + corr J i k * corr J j l + corr J i l * corr J j k

theorem linearSpin_fourth (J : Interaction V) (hL : Lebowitz J)
    {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (zeroLaw J).mean (fun s ↦ (linearSpin a s.val)^4) ≤
      3 * (quad (correlationMatrix J) a)^2 := by
  let μ := zeroLaw J
  let A (i j k l : V) := a i * a j * a k * a l
  let c := corr J
  have hf (s : State (∅ : Finset V) (fun _ ↦ false)) :
      (linearSpin a s.val)^4 = ∑ i, ∑ j, ∑ k, ∑ l,
        A i j k l * (spin (s.val i) * spin (s.val j) * spin (s.val k) * spin (s.val l)) := by
    rw [show (4 : ℕ) = 2 + 1 + 1 by decide, pow_add, pow_add, pow_two, pow_one]
    unfold linearSpin
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    unfold A
    ring
  have hpair : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (c i j * c k l)) =
      (quad (correlationMatrix J) a)^2 := by
    unfold quad correlationMatrix
    rw [pow_two]
    simp only [mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    unfold A c
    ring
  have hpair₂ : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (c i k * c j l)) =
      (quad (correlationMatrix J) a)^2 := by
    rw [← hpair]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    unfold A
    ring
  have hpair₃ : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * (c i l * c j k)) =
      (quad (correlationMatrix J) a)^2 := by
    rw [← hpair]
    apply sum_congr rfl
    intro i _
    conv_lhs =>
      enter [2, j]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    unfold A
    ring
  change μ.mean _ ≤ _
  simp_rw [hf, μ.mean_sum, μ.mean_smul]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, A i j k l *
        (c i j * c k l + c i k * c j l + c i l * c j k) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left (hL i j k l)
        (mul_nonneg (mul_nonneg (mul_nonneg (ha i) (ha j)) (ha k)) (ha l))
    _ = _ := by
      simp only [mul_add, sum_add_distrib, hpair, hpair₂, hpair₃]
      ring

theorem linearSpin_flip (a : V → ℝ) (s : Config V) :
    linearSpin a (flip s) = -linearSpin a s := by
  simp [linearSpin, flip, mul_neg, sum_neg_distrib]

theorem linearSpin_tail_symm (J : Interaction V) (a : V → ℝ) (u : ℝ) :
    (zeroLaw J).prob (fun s ↦ u ≤ linearSpin a s.val) =
      (zeroLaw J).prob (fun s ↦ linearSpin a s.val ≤ -u) := by
  classical
  unfold Law.prob zeroLaw
  change pinnedMean J 0 ∅ (fun _ ↦ false) (fun s ↦ if u ≤ linearSpin a s then 1 else 0) =
    pinnedMean J 0 ∅ (fun _ ↦ false) (fun s ↦ if linearSpin a s ≤ -u then 1 else 0)
  calc
    _ = pinnedMean J 0 ∅ (flip (fun _ ↦ false)) (fun s ↦ if u ≤ linearSpin a s then 1 else 0) :=
      pinnedMean_congr J 0 ∅ (by simp [Agrees]) _
    _ = _ := by
      rw [pinnedMean_flip]
      congr 1
      funext s
      have he : u ≤ -linearSpin a s ↔ linearSpin a s ≤ -u := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      simp only [linearSpin_flip, he]

theorem linearSpin_both_tails (J : Interaction V) (hL : Lebowitz J)
    {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) {v : ℝ} (hv : 0 < v)
    (hV : quad (correlationMatrix J) a = v) :
    3/32 ≤ (zeroLaw J).prob (fun s ↦ Real.sqrt v / 2 ≤ linearSpin a s.val) ∧
      3/32 ≤ (zeroLaw J).prob (fun s ↦ linearSpin a s.val ≤ -(Real.sqrt v / 2)) := by
  classical
  let μ := zeroLaw J
  let r := Real.sqrt v / 2
  have hr : 0 < r := div_pos (Real.sqrt_pos_of_pos hv) (by norm_num)
  have h4 := linearSpin_fourth J hL ha
  rw [hV] at h4
  have hP := μ.paley_quarter (fun s ↦ linearSpin a s.val) hv ((corr_quad J a).symm.trans hV) h4
  have hs := linearSpin_tail_symm J a r
  change 3/16 ≤ μ.prob (fun s ↦ r ≤ |linearSpin a s.val|) at hP
  have hp : (fun s : State (∅ : Finset V) (fun _ ↦ false) ↦ r ≤ |linearSpin a s.val|) =
      (fun s ↦ r ≤ linearSpin a s.val ∨ linearSpin a s.val ≤ -r) := by
    funext s
    exact propext (le_abs.trans (or_congr Iff.rfl ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩))
  rw [hp, μ.prob_or_disjoint _ _ (fun s h1 h2 ↦ by linarith), ← hs] at hP
  exact ⟨by linarith, by rw [← hs]; linarith⟩

theorem exists_nonnegative_direction (J : Interaction V) (hc : MonotoneBoundaryCoupling J)
    {r : ℝ} (hr : 0 ≤ r) (h : r < matrixNorm (correlationMatrix J)) :
    ∃ a : V → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, (a i)^2) = 1 ∧
      r < quad (correlationMatrix J) a := by
  let M := correlationMatrix J
  let L := matrixOp M
  have hSym : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_symm M (corr_symm J))
  change r < ‖L‖ at h
  rw [L.norm_eq_iSup_rayleighQuotient hSym] at h
  obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup h
  have hv' : v ≠ 0 := by
    intro e
    subst v
    simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero] at hv
    linarith
  have hn := norm_pos_iff.mpr hv'
  let a i := |WithLp.ofLp v i| / ‖v‖
  refine ⟨a, fun i ↦ div_nonneg (abs_nonneg _) hn.le, ?_, ?_⟩
  · change (∑ i, (|WithLp.ofLp v i| / ‖v‖)^2) = 1
    simp_rw [div_pow, sq_abs, div_eq_mul_inv]
    rw [← sum_mul, sumSq_norm]
    exact mul_inv_cancel₀ (sq_pos_of_pos hn).ne'
  · rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, ← quad_inner] at hv
    rw [abs_of_nonneg (div_nonneg (corr_quad_nonneg J _) (sq_nonneg _)),
      lt_div_iff₀ (sq_pos_of_pos hn)] at hv
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hn)).mp
    apply hv.trans_le
    have hh : quad M a * ‖v‖^2 = quad M (fun i ↦ |WithLp.ofLp v i|) := by
      unfold quad
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_comm _ (‖v‖^2), ← mul_assoc]
      simp only [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [a]
      field_simp
    rw [hh]
    unfold quad
    simp only [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    let x := WithLp.ofLp v i
    let y := WithLp.ofLp v j
    have hp := mul_le_mul_of_nonneg_right (le_abs_self (x*y)) (corr_nonneg J hc i j)
    rw [abs_mul] at hp
    convert hp using 1 <;> simp only [M, correlationMatrix, x, y] <;> ring

end Ising
