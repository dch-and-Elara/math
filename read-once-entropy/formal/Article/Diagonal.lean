import Article.Growth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Direct antiderivative on the finite interval. It also gives the
improper integral without interchanging the singular endpoint and a sum. -/
namespace ReadOnce
open Real Filter Set Topology
noncomputable section
set_option maxHeartbeats 950000

def tailBound (x : ℝ) := cap - series (1/x) + D x
def diag (x : ℝ) := tailBound x - G x/x

@[simp] theorem diag_one : diag 1 = 0 := by
  rw [diag,tailBound,one_div,inv_one,series_one,G_eq]
  norm_num [R,D,L]
  ring

theorem maps_inv : MapsTo (fun x : ℝ => 1/x) (Ici 1) (Icc 0 1) := by
  intro x hx
  have xp : 0<x := lt_of_lt_of_le zero_lt_one hx
  exact ⟨one_div_nonneg.mpr xp.le,(div_le_one xp).mpr hx⟩

theorem cont_tail : ContinuousOn tailBound (Ici 1) := by
  have e : ContinuousOn (fun x : ℝ => 1/x) (Ici 1) :=
    continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
  exact (continuousOn_const.sub (continuous_series.comp e maps_inv)).add cont_D.continuousOn

theorem cont_diag : ContinuousOn diag (Ici 1) :=
  cont_tail.sub (cont_G.continuousOn.div continuousOn_id
    (fun _ hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)))

theorem deriv_tail {x : ℝ} (hx : 1 < x) : HasDerivAt tailBound (D x/x) x := by
  have pos : 0 < x := by linarith
  have r := derivative_series (one_div_pos.mpr pos) ((div_lt_one pos).mpr hx)
  have e := r.comp x ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) pos.ne')
  convert (e.const_sub cap).add (deriv_D hx) using 1
  · rfl
  rw [derivative_identity hx]
  field_simp
  ring

theorem deriv_diag {x : ℝ} (hx : 1 < x) : HasDerivAt diag (G x/x^2) x := by
  have pos : 0 < x := by linarith
  convert (deriv_tail hx).sub ((deriv_G x).div (hasDerivAt_id' x) pos.ne') using 1
  · rfl
  field_simp
  ring

theorem diag_integral {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1:ℝ)..x, G t/t^2 = diag x := by
  have h : ContinuousOn (fun t => G t/t^2) (Icc 1 x) := by
    exact cont_G.continuousOn.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (by linarith [hy.1] : y ≠ 0))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (cont_diag.mono Icc_subset_Ici_self)
    (fun y hy => deriv_diag hy.1) (h.intervalIntegrable_of_Icc hx)
  rwa [diag_one,sub_zero] at e

theorem tail_limit : Tendsto tailBound atTop (𝓝 cap) := by
  have i : Tendsto (fun x : ℝ => 1/x) atTop (𝓝[ Icc 0 1 ] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      eventually_atTop.2 ⟨1,fun x hx => maps_inv (mem_Ici.mpr hx)⟩⟩
  have l := (continuous_series (0:ℝ) ⟨le_rfl,zero_le_one⟩).tendsto.comp i
  rw [series_zero] at l
  simpa only [sub_zero,add_zero] using! (tendsto_const_nhds (x:=cap) |>.sub l).add limit_D

theorem diag_limit : Tendsto diag atTop (𝓝 cap) := by
  simpa only [sub_zero] using! tail_limit.sub limit_G

theorem integral_limit :
    Tendsto (fun x => ∫ t in (1:ℝ)..x, G t/t^2) atTop (𝓝 (π^2/2)) :=
  diag_limit.congr' (eventually_atTop.mpr ⟨1,fun _ h => (diag_integral h).symm⟩)

theorem tail_le {x : ℝ} (hx : 1 ≤ x) : diag x + G x/x ≤ cap := by
  have mono : MonotoneOn tailBound (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun y => D y/y) (convex_Ici _) cont_tail
    · rw [interior_Ici]
      exact fun _ hy => (deriv_tail hy).hasDerivWithinAt
    rw [interior_Ici]
    intro y hy
    have h := zero_lt_one.trans (mem_Ioi.mp hy)
    exact div_nonneg (D_pos h).le h.le
  rw [diag,sub_add_cancel]
  exact ge_of_tendsto tail_limit (eventually_atTop.mpr
    ⟨x,fun y hy => mono (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy⟩)

#print axioms integral_limit
end
end ReadOnce
