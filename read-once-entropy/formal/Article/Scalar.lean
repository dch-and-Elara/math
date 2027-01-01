import Article.Correction

namespace ReadOnce
open Real Set Filter Topology
noncomputable section
set_option maxHeartbeats 880000

def G (x : ℝ) := phi x 1
def L (x : ℝ) := x * log x
def D (x : ℝ) := 2*(L (x+1) + L (x-1) - 2*L x)
def R (x : ℝ) := x^2 * log x

theorem phi_scale (x t a : ℝ) : phi (a*x) (a*t) = a^2*phi x t := by
  unfold phi
  rw [←mul_add,←mul_sub,mul_pow,mul_pow,mul_pow,mul_pow]
  simp only [mass_mul]
  ring

theorem phi_value {t : ℝ} (ht : t ≠ 0) (x : ℝ) : phi x t = t^2*G (x/t) := by
  rw [G,←phi_scale,mul_one,mul_div_cancel₀ _ ht]

@[simp] theorem phi_neg (x t : ℝ) : phi (-x) t = phi x t := by
  unfold phi
  rw [neg_sq,show -x+t = -(x-t) by ring,show -x-t = -(x+t) by ring,neg_sq,neg_sq,
    add_comm (mass ((x-t)^2))]

@[simp] theorem G_neg (x : ℝ) : G (-x) = G x := phi_neg _ _
@[simp] theorem G_abs (x : ℝ) : G |x| = G x := by
  rcases abs_choice x with e|e <;> simp [e]
@[simp] theorem G_zero : G 0 = 0 := by norm_num [G,phi]

theorem G_eq (x : ℝ) : G x = R (x+1) + R (x-1) - 2*R x := by
  unfold G phi
  rw [one_pow,mass_one]
  simp only [R,mass,Real.log_pow,Nat.cast_ofNat]
  ring

@[fun_prop] theorem cont_L : Continuous L := continuous_mul_log
@[fun_prop] theorem cont_D : Continuous D := by unfold D;fun_prop

theorem deriv_R (x : ℝ) : HasDerivAt R (2*L x + x) x := by
  by_cases h : x=0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have l : Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 (L 0)) := cont_L.continuousAt.continuousWithinAt
    have e : (fun t => t⁻¹ • (R (0+t)-R 0)) = L := by
      funext y
      by_cases h : y=0
      · simp [h,L,R]
      simp only [R,L,zero_add,zero_pow (by decide : 2≠0),zero_mul,sub_zero,smul_eq_mul]
      field_simp
    rw [e]
    simpa [L] using l
  have e := ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).log h)
  convert e using 1
  · rfl
  simp only [Pi.pow_apply,L,Nat.cast_ofNat,show 2-1 = 1 by rfl,pow_one,mul_one]
  field_simp

theorem deriv_G (x : ℝ) : HasDerivAt G (D x) x := by
  have eq : G = fun x => R (x+1) + R (x-1) - 2*R x := funext G_eq
  rw [eq]
  have a := (deriv_R (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  have b := (deriv_R (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  convert (a.add b).sub ((deriv_R x).const_mul 2) using 1
  · rfl
  unfold D
  ring

@[fun_prop] theorem cont_G : Continuous G := continuous_iff_continuousAt.mpr fun x =>
  (deriv_G x).continuousAt

theorem D_pos {x : ℝ} (hx : 0 < x) : 0 < D x := by
  unfold D
  apply mul_pos (by norm_num)
  rcases lt_or_ge x 1 with h|h
  · have h1 : 0 < L (x+1) := mul_pos (by linarith) (Real.log_pos (by linarith))
    have h2 : 0 < L (x-1) := by
      unfold L
      rw [←Real.log_abs,abs_of_neg (by linarith : x-1<0)]
      exact mul_pos_of_neg_of_neg (by linarith) (Real.log_neg (by linarith) (by linarith))
    have h3 : L x < 0 := mul_neg_of_pos_of_neg hx (Real.log_neg hx h)
    linarith
  have e := Real.strictConvexOn_mul_log.2 (show x+1 ∈ Ici (0:ℝ) by simp;linarith)
    (show x-1 ∈ Ici (0:ℝ) from sub_nonneg.mpr h) (by linarith)
    (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*(x+1)+1/2*(x-1)=x by ring] at e
  unfold L
  linarith

theorem increasing : StrictMonoOn G (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) cont_G.continuousOn
  rw [interior_Ici]
  exact fun x hx => (deriv_G x).deriv.symm ▸ D_pos hx

theorem G_nonneg (x : ℝ) : 0 ≤ G x := by
  rw [←G_abs]
  exact G_zero.ge.trans (increasing.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x))

end
end ReadOnce
