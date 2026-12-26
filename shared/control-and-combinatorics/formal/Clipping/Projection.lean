import Gaussian.GaussianModel
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

namespace Journal.Gaussian

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Radial projection of the receiver's action onto the ball centered at
its observation, for nonnegative radius. -/
noncomputable def receiverClip {d : ℕ} (B : ℝ) (y v : Signal d) : Signal d :=
  if ‖v - y‖ ≤ B then v else y + (B / ‖v - y‖) • (v - y)

@[fun_prop] theorem measurable_receiverClip {d : ℕ} (B : ℝ) :
    Measurable (fun z : Signal d × Signal d => receiverClip B z.1 z.2) := by
  unfold receiverClip
  have h₁ : Measurable (fun z : Signal d × Signal d => ‖z.2 - z.1‖) := by fun_prop
  have h₂ : Measurable (fun z : Signal d × Signal d => z.1 + (B / ‖z.2 - z.1‖) • (z.2 - z.1)) := by
    fun_prop
  exact measurable_snd.piecewise (measurableSet_le h₁ measurable_const) h₂

theorem receiverClip_eq_of_le {d : ℕ} {B : ℝ} {y v : Signal d} (h : ‖v - y‖ ≤ B) :
    receiverClip B y v = v := ite_eq_left h

theorem receiverClip_norm_offset_le {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (y v : Signal d) :
    ‖receiverClip B y v - y‖ ≤ B := by
  by_cases h : ‖v - y‖ ≤ B
  · simp [receiverClip, h]
  · have hn : 0 < ‖v - y‖ := hB.trans_lt (lt_of_not_ge h)
    rw [receiverClip, ite_eq_right h, add_comm y, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hB hn.le), div_mul_cancel₀ _ hn.ne']
 
/-- The clipped action minimizes distance from the old action over the
closed ball. -/
theorem receiverClip_nearest {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (y v w : Signal d)
    (hw : ‖w - y‖ ≤ B) : ‖v - receiverClip B y v‖ ≤ ‖v - w‖ := by
  by_cases hv : ‖v - y‖ ≤ B
  · rw [receiverClip_eq_of_le hv, sub_self, norm_zero]
    exact norm_nonneg _
  · have hr : 0 < ‖v - y‖ := hB.trans_lt (lt_of_not_ge hv)
    let a := B / ‖v - y‖
    have ha : a ≤ 1 := (div_le_one₀ hr).2 (lt_of_not_ge hv).le
    have hmul : a * ‖v - y‖ = B := div_mul_cancel₀ _ hr.ne'
    have hd : v - receiverClip B y v = (1 - a) • (v - y) := by
      rw [receiverClip, ite_eq_right hv]
      change v - (y + a • (v - y)) = _
      rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    rw [hd, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha), sub_mul, one_mul, hmul]
    have ht : ‖v - y‖ ≤ ‖v - w‖ + ‖w - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

private theorem radial_dist_sq_le {d : ℕ} (x z : Signal d) {B : ℝ}
    (hB : 0 ≤ B) (hx : ‖x‖ ≤ B) (hz : B < ‖z‖) :
    ‖x - (B / ‖z‖) • z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  let a := B / ‖z‖
  have hr : 0 < ‖z‖ := hB.trans_lt hz
  have ha : 0 ≤ a := div_nonneg hB hr.le
  have ha₁ : a ≤ 1 := (div_le_one₀ hr).2 hz.le
  have hmul : a * ‖z‖ = B := div_mul_cancel₀ _ hr.ne'
  have hinner : ⟪x, z⟫ ≤ a * ‖z‖ ^ 2 := by
    calc
      _ ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
      _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right hx hr.le
      _ = _ := by rw [← hmul, pow_two, mul_assoc]
  change ‖x - a • z‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq (x - a • z), ← real_inner_self_eq_norm_sq (x - z),
    real_inner_sub_sub_self, real_inner_sub_sub_self]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg ha, mul_pow]
  have h : 0 ≤ (1 - a) * ((1 - a) * ‖z‖ ^ 2 + 2 * (a * ‖z‖ ^ 2 - ⟪x, z⟫)) := by
    exact mul_nonneg (sub_nonneg.mpr ha₁)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ha₁) (sq_nonneg _))
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hinner)))
  linarith only [show (1 - a) * ((1 - a) * ‖z‖ ^ 2 + 2 * (a * ‖z‖ ^ 2 - ⟪x, z⟫)) =
    (‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2) -
      (‖x‖ ^ 2 - 2 * (a * ⟪x, z⟫) + a ^ 2 * ‖z‖ ^ 2) by ring, h]

theorem receiverClip_error_sq_le_of_inside {d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (u y v : Signal d) (hu : ‖u - y‖ ≤ B) :
    ‖u - receiverClip B y v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  by_cases hv : ‖v - y‖ ≤ B
  · rw [receiverClip_eq_of_le hv]
  · rw [receiverClip, ite_eq_right hv]
    have hu₁ : u - (y + (B / ‖v - y‖) • (v - y)) =
        (u - y) - (B / ‖v - y‖) • (v - y) := sub_add_eq_sub_sub _ _ _
    have hu₂ : u - v = (u - y) - (v - y) := by abel
    rw [hu₁, hu₂]
    exact radial_dist_sq_le (u - y) (v - y) hB hu (lt_of_not_ge hv)

theorem receiverClip_error_sq_le_of_outside {d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (u y v : Signal d) (hu : B < ‖y - u‖) :
    ‖u - receiverClip B y v‖ ^ 2 ≤ 4 * ‖y - u‖ ^ 2 := by
  have htriangle : ‖u - receiverClip B y v‖ ≤ ‖u - y‖ + ‖receiverClip B y v - y‖ :=
    calc
      _ = ‖(u - y) - (receiverClip B y v - y)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hnorm : ‖u - receiverClip B y v‖ ≤ 2 * ‖y - u‖ := by
    rw [norm_sub_rev u y] at htriangle
    linarith [receiverClip_norm_offset_le hB y v]
  calc
    _ ≤ (2 * ‖y - u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by ring

#print axioms measurable_receiverClip
#print axioms receiverClip_nearest
#print axioms receiverClip_error_sq_le_of_inside
#print axioms receiverClip_error_sq_le_of_outside

end Journal.Gaussian
