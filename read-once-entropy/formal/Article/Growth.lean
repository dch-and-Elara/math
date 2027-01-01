import Article.Concavity
import Article.Series

namespace ReadOnce
open Real Filter Set Topology
noncomputable section
set_option maxHeartbeats 850000

theorem add_log {x : ℝ} (h : 1 < x) :
    log (1+1/x) = log (x+1) - log x := by
  rw [show 1+1/x = (x+1)/x by field_simp,Real.log_div (by linarith) (by linarith)]

theorem sub_log {x : ℝ} (h : 1 < x) :
    log (1-1/x) = log (x-1) - log x := by
  rw [show 1-1/x = (x-1)/x by field_simp,Real.log_div (by linarith) (by linarith)]

theorem derivative_identity {x : ℝ} (hx : 1 < x) :
    D x / x = 2*diffLog (1/x) / x + curvature x := by
  rw [curvature,log_parts hx,diffLog,add_log hx,sub_log hx]
  unfold D L
  field_simp
  ring

theorem growth {x : ℝ} (h : 1 < x) :
    D x ≤ 4/x ∧ G x ≤ 4 + 2*log x := by
  have xp : 0 < x := by linarith
  have inv : 1/x < 1 := (div_lt_one xp).mpr h
  have a : log (x+1) - log x ≤ 1/x := by
    rw [←add_log h]
    simpa using Real.log_le_sub_one_of_pos (show 0<1+1/x by positivity)
  have b : log (x-1) - log x ≤ -(1/x) := by
    rw [←sub_log h]
    simpa using Real.log_le_sub_one_of_pos (show 0<1-1/x by linarith)
  constructor
  · unfold D L
    have e : (x+1)*(1/x)+(x-1)*(-(1/x)) = 2/x := by field_simp;ring
    rw [show (4:ℝ)/x=2*(2/x) by ring]
    linarith [mul_le_mul_of_nonneg_left a (by linarith : 0≤x+1),
      mul_le_mul_of_nonneg_left b (by linarith : 0≤x-1)]
  rw [G_eq]
  unfold R
  have e : (x+1)^2*(1/x)+(x-1)^2*(-(1/x)) = 4 := by field_simp;ring
  linarith [mul_le_mul_of_nonneg_left a (sq_nonneg (x+1)),mul_le_mul_of_nonneg_left b (sq_nonneg (x-1))]

theorem limit_D : Tendsto D atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id (a:= (4:ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x h using (D_pos h).le
  filter_upwards [eventually_gt_atTop 1] with x h using (growth h).1

theorem limit_G : Tendsto (fun x => G x / x) atTop (𝓝 0) := by
  have l : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have b : Tendsto (fun x : ℝ => (4+2*log x)/x) atTop (𝓝 0) := by
    have a : Tendsto (fun x : ℝ => 4/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simp_rw [add_div,mul_div_assoc]
    simpa using a.add (l.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x h using div_nonneg (G_nonneg x) h
  filter_upwards [eventually_gt_atTop 1] with x h using
    div_le_div_of_nonneg_right (growth h).2 (by linarith)

end
end ReadOnce
