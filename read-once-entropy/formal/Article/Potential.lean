import Article.Path
import Mathlib.Analysis.Calculus.FDeriv.Extend

namespace ReadOnce
open Set Filter Real Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem tail_deriv_closed {x : ℝ} (hx : 1 ≤ x) :
    HasDerivWithinAt tailBound (D x/x) (Ici 1) x := by
  rcases hx.eq_or_lt with rfl|h
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 1)
    · exact fun y hy => (deriv_tail hy).differentiableAt.differentiableWithinAt
    · exact (cont_tail _ self_mem_Ici).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    have e : ContinuousAt (fun z => D z / z) 1 :=
      cont_D.continuousAt.div continuousAt_id (by norm_num)
    exact (e.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).mono fun _ hy => (deriv_tail hy).deriv.symm)
  exact (deriv_tail h).hasDerivWithinAt

def partialY (x y : ℝ) := 2*G (min x y)/(x+y)^2 +
  D (min x y)*(1/min x y - time x y) * (if y ≤ x then 1 else 0)

theorem partial_form {x y : ℝ} :
    partialY x y = 2*G x/(x+y)^2 + rate x (min x y) := by
  rcases le_total y x with h|h
  · rw [partialY,min_eq_right h,ite_eq_left h,rate]; ring
  rcases h.eq_or_lt with rfl|k
  · rw [partialY,min_self,rate,time_diag]; ring
  rw [partialY,min_eq_left h,rate,time_diag,ite_eq_right k.not_ge];ring

theorem rate_closed {x y : ℝ} (b : 1 ≤ y) (h : y ≤ x) : 0 ≤ rate x y := by
  have yp : 0 < y := by linarith
  have z : 0 < x+y := by linarith
  have e : rate x y =
      ((x-y)^2*D y + 2*y*(D y*(x-y)-(G x-G y))) / (y*(x+y)^2) := by
    unfold rate time
    field_simp
    ring
  rw [e]
  have h1 := D_pos yp
  have h2 := sub_nonneg.mpr (tangent b h)
  positivity

theorem partial_cont :
    ContinuousOn (fun z : ℝ × ℝ => partialY z.1 z.2) (Ici 1 ×ˢ Ici 1) := by
  apply ContinuousOn.congr (f:=fun z => 2*G z.1/(z.1+z.2)^2 + rate z.1 (min z.1 z.2))
  · intro p hp
    have a : 1 ≤ p.1 := hp.1
    have b : 1 ≤ p.2 := hp.2
    have s : p.1+p.2 ≠ 0 := by linarith
    have t : min p.1 p.2 ≠ 0 := by linarith [le_min a b]
    have u : p.1 + min p.1 p.2 ≠ 0 := by linarith [le_min a b]
    apply ContinuousAt.continuousWithinAt
    unfold rate time
    have ss := pow_ne_zero 2 s
    have uu := pow_ne_zero 2 u
    fun_prop (disch:=first | assumption | simpa using ss | simpa using uu)
  exact fun _ _ => partial_form

theorem V_deriv {x y : ℝ} (a : 1 ≤ x) (b : 1 ≤ y) :
    HasDerivWithinAt (V x) (partialY x y) (Ici 1) y := by
  have d := deriv_time (show 0 < x+y by linarith)
  have l (e : y ≤ x) : HasDerivWithinAt (V x) (partialY x y) (Icc 1 x) y := by
    have z := (tail_deriv_closed b).sub
      ((d.mul (deriv_G y)).hasDerivWithinAt (s:=Ici 1))
    rw [show partialY x y = D y/y - (-2/(x+y)^2*G y + time x y*D y) by
      rw [partialY,min_eq_right e,ite_eq_left e];ring]
    exact z.congr_mono (fun _ k => by rw [V,min_eq_right k.2];rfl)
      (by rw [V,min_eq_right e];rfl) Icc_subset_Ici_self
  have r (e : x ≤ y) : HasDerivWithinAt (V x) (partialY x y) (Ici x) y := by
    have z := (d.mul_const (G x)).const_sub (tailBound x)
    rw [show partialY x y = -(-2/(x+y)^2 * G x) by
      rcases e.eq_or_lt with rfl|k
      · rw [partialY,min_self,time_diag];ring
      rw [partialY,min_eq_left e,ite_eq_right k.not_ge];ring]
    exact z.hasDerivWithinAt.congr_of_mem (fun _ k => by rw [V,min_eq_left k]) e
  rcases lt_trichotomy y x with h|h|h
  · rw [←hasDerivWithinAt_inter (Iic_mem_nhds h)]
    exact l h.le
  · subst y
    have z := (l le_rfl).union (r le_rfl)
    exact z.mono fun u hu => (le_total u x).imp (fun w => ⟨hu,w⟩) id
  exact ((r h.le).hasDerivAt (Ici_mem_nhds h)).hasDerivWithinAt

theorem V_inequality {x y : ℝ} (a : 1 ≤ x) (b : 1 ≤ y) :
    2*G x/(x+y)^2 ≤ partialY x y := by
  rw [partial_form]
  exact le_add_of_nonneg_right (rate_closed (le_min a b) (min_le_left _ _))

def potential (r s : ℝ) := V (2*r) (2*s)
theorem partial_original {r s : ℝ} (a : 1/2 ≤ r) (b : 1/2 ≤ s) :
    HasDerivWithinAt (potential r) (2*partialY (2*r) (2*s)) (Ici (1/2)) s ∧
    HasDerivWithinAt (fun t => potential t r) (2*partialY (2*r) (2*s)) (Ici (1/2)) s ∧
    fee r/(r+s)^2 ≤ 2*partialY (2*r) (2*s) := by
  have ar : 1 ≤ 2*r := by linarith
  have bs : 1 ≤ 2*s := by linarith
  have e : HasDerivWithinAt (potential r) (2*partialY (2*r) (2*s)) (Ici (1/2)) s := by
    rw [mul_comm]
    have z : HasDerivWithinAt (fun u : ℝ => 2*u) 2 (Ici (1/2)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2:ℝ)).hasDerivWithinAt (s:=Ici (1/2))
    exact (V_deriv ar bs).comp s z (fun u hu => by
      change 1/2 ≤ u at hu
      change 1 ≤ 2*u
      linarith)
  refine ⟨e,e.congr_of_mem (fun _ _ => V_swap _ _) b,?_⟩
  have w := V_inequality ar bs
  have k : fee r/(r+s)^2 = 2*(2*G (2*r)/(2*r+2*s)^2) := by
    rw [fee,←mul_add,mul_pow]; field_simp
  rw [k]
  exact mul_le_mul_of_nonneg_left w (by norm_num)

theorem diagonal_partial (r : ℝ) :
    2*partialY (2*r) (2*r) = fee r/(4*r^2) := by
  rw [partialY,min_self,time_diag,fee]
  ring

#print axioms partial_cont
#print axioms partial_original
#print axioms diagonal_partial
end
end ReadOnce
