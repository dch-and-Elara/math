import Article.Diagonal

/-! Coordinates x = 2μ/t, y = 2(1-μ)/t. The barrier for an increase of y
at fixed x is the potential plus the remaining time times G(x).
The min formula avoids differentiating across the diagonal. -/
namespace ReadOnce
open Real Filter Set Topology
noncomputable section
set_option maxHeartbeats 1300000

def time (x y : ℝ) := 2/(x+y)
def V (x y : ℝ) := tailBound (min x y) - time x y*G (min x y)
def terminal (x y : ℝ) := time x y*G ((x-y)/2)
def P (x y : ℝ) := V x y + terminal x y
def barrier (x y : ℝ) := tailBound y + time x y*(G x-G y)

theorem time_swap (x y : ℝ) : time x y = time y x := by rw [time,time,add_comm]
theorem V_swap (x y : ℝ) : V x y = V y x := by rw [V,V,min_comm,time_swap]
theorem terminal_swap (x y : ℝ) : terminal x y = terminal y x := by
  rw [terminal,terminal,time_swap,show (x-y)/2 = -((y-x)/2) by ring,G_neg]
theorem P_swap (x y : ℝ) : P x y = P y x := by rw [P,P,V_swap,terminal_swap]
theorem time_pos {x y : ℝ} (a : 1 ≤ x) (b : 1 ≤ y) : 0 < time x y :=
  div_pos (by norm_num) (by linarith)
theorem time_diag (x : ℝ) : time x x = 1/x := by rw [time,←two_mul];ring
theorem V_diag (x : ℝ) : V x x = diag x := by
  rw [V,min_self,time_diag,diag];ring
theorem P_diag (x : ℝ) : P x x = diag x := by simp [P,terminal,V_diag]

theorem deriv_time {x y : ℝ} (h : 0 < x+y) :
    HasDerivAt (time x) (-2/(x+y)^2) y := by
  convert (hasDerivAt_const y (2:ℝ)).div ((hasDerivAt_id' y).const_add x) h.ne' using 1
  · rfl
  ring

def rate (x y : ℝ) := D y/y + (-2/(x+y)^2 * (G x-G y) + time x y * (-D y))

theorem deriv_barrier {x y : ℝ} (a : 1 ≤ x) (b : 1 < y) :
    HasDerivAt (barrier x) (rate x y) y := by
  have t := deriv_time (show 0 < x+y by linarith)
  exact (deriv_tail b).add (t.mul ((deriv_G y).const_sub (G x)))

theorem rate_nonneg {x y : ℝ} (b : 1 < y) (h : y ≤ x) : 0 ≤ rate x y := by
  have yp : 0 < y := by linarith
  have z : 0 < x+y := by linarith
  have e : rate x y =
      ((x-y)^2*D y + 2*y*(D y*(x-y)-(G x-G y))) / (y*(x+y)^2) := by
    unfold rate time
    field_simp
    ring
  rw [e]
  have h1 := D_pos yp
  have h2 := sub_nonneg.mpr (tangent b.le h)
  positivity

theorem mono_barrier {x : ℝ} (a : 1 ≤ x) : MonotoneOn (barrier x) (Icc 1 x) := by
  have t : ContinuousOn (time x) (Icc 1 x) := fun y hy =>
    (deriv_time (show 0 < x+y by linarith [hy.1])).continuousAt.continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=rate x) (convex_Icc _ _) ?_ ?_ ?_
  · exact (cont_tail.mono Icc_subset_Ici_self).add
      (t.mul (continuousOn_const.sub cont_G.continuousOn))
  · rw [interior_Icc]
    exact fun y hy => (deriv_barrier a hy.1).hasDerivWithinAt
  rw [interior_Icc]
  exact fun y hy => rate_nonneg hy.1 hy.2.le

theorem barrier_eq (x y : ℝ) :
    V x y + time x y*G x = barrier x (min x y) := by
  rcases le_total y x with h|h
  · rw [V,min_eq_right h,barrier];ring
  rw [V,min_eq_left h,barrier];ring

theorem step_bound {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : y ≤ z) :
    V x y + (time x y - time x z)*G x ≤ V x z := by
  have e := mono_barrier hx (show min x y ∈ Icc 1 x from ⟨le_min hx hy,min_le_left _ _⟩)
    (show min x z ∈ Icc 1 x from ⟨le_min hx (hy.trans hz),min_le_left _ _⟩)
    (min_le_min le_rfl hz)
  rw [←barrier_eq,←barrier_eq] at e
  linarith

theorem deficit {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 < time x y * (G (max x y) - G ((x-y)/2)) ∧
      time x y * (G (max x y) - G ((x-y)/2)) ≤ cap - P x y := by
  have m := le_max_left x y
  have n := le_max_right x y
  have lt : |(x-y)/2| < max x y := abs_lt.mpr ⟨by linarith,by linarith⟩
  have l := increasing (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (by linarith : 0≤max x y)) lt
  rw [G_abs] at l
  refine ⟨mul_pos (time_pos hx hy) (sub_pos.mpr l),?_⟩
  have h : V x y + time x y * G (max x y) ≤ cap := by
    rcases le_total y x with h|h
    · rw [max_eq_left h]
      have e := step_bound hx hy h
      rw [time_diag,V_diag] at e
      have t := tail_le hx
      rw [div_eq_mul_one_div] at t
      linarith
    rw [max_eq_right h,V_swap,time_swap]
    have e := step_bound hy hx h
    rw [time_diag,V_diag] at e
    have t := tail_le hy
    rw [div_eq_mul_one_div] at t
    linarith
  unfold P terminal
  linarith

end
end ReadOnce
