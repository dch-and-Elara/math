import OddWheelOriginalCurvature

/-! Analytic one-dimensional core of the exact three-choice base case.
This leaf does not assert the all-simplex maximum or the whole L32 UID. -/
namespace MFS.OddWheelThreeChoiceAnalytic
open MFS.OddWheelCurvature
open Set Filter
open scoped Topology
noncomputable section

def g (a : ℝ) : ℝ := 2*phi a+phi (1-2*a)
def gPrime (a : ℝ) : ℝ := 2*deriv phi a-2*deriv phi (1-2*a)
def gamma : ℝ := (K0-1)/(2*K0-1)

private theorem denominator_pos : 0<2*K0-1 := by linarith only [K0_bounds.1]

theorem gamma_bounds : 0<gamma ∧ gamma<1/3 :=
  ⟨div_pos (by linarith only [K0_bounds.1]) denominator_pos,
    (div_lt_iff₀ denominator_pos).mpr (by linarith only [K0_bounds.2])⟩

private theorem continuous_g : Continuous g :=
  (continuous_const.mul continuous_phi).add
    (continuous_phi.comp (continuous_const.sub (continuous_const.mul continuous_id)))

@[simp] private theorem g_zero : g 0=0 := by simp [g]
private theorem g_third : g (1/3)=0 := by
  unfold g
  rw [show (1:ℝ)-2*(1/3)=1/3 by norm_num,phi_third]
  norm_num

private theorem reflected_inner {a : ℝ} (ha : a∈Ioo 0 (1/2)) : (1-2*a:ℝ)∈Ioo 0 1 :=
  ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
private theorem a_inner {a : ℝ} (ha : a∈Ioo 0 (1/2)) : a∈Ioo 0 1 :=
  ⟨ha.1,by linarith only [ha.2]⟩

private theorem reflect_two_deriv (a : ℝ) : HasDerivAt (fun t : ℝ=>1-2*t) (-2:ℝ) a := by
  simpa using! (hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id' a).const_mul 2)

private theorem hasDeriv_g {a : ℝ} (ha : a∈Ioo 0 (1/2)) : HasDerivAt g (gPrime a) a := by
  have h1 := phi_hasDerivAt (a_inner ha)
  have h2 := phi_hasDerivAt (reflected_inner ha)
  unfold gPrime
  rw [h1.deriv,h2.deriv]
  convert (h1.const_mul 2).add (h2.comp a (reflect_two_deriv a)) using 1 <;> try rfl
  ring

private def gSecond (a : ℝ) : ℝ := 2*(-(1/a)+K0/(1-a))+4*(-(1/(1-2*a))+K0/(1-(1-2*a)))

private theorem hasDeriv_gPrime {a : ℝ} (ha : a∈Ioo 0 (1/2)) :
    HasDerivAt gPrime (gSecond a) a := by
  have h1 := actual_second_hasDerivAt (a_inner ha)
  have h2 := actual_second_hasDerivAt (reflected_inner ha)
  convert (h1.const_mul 2).sub ((h2.comp a (reflect_two_deriv a)).const_mul 2) using 1 <;> try rfl
  unfold gSecond
  ring

private theorem hasDeriv_deriv_g {a : ℝ} (ha : a∈Ioo 0 (1/2)) :
    HasDerivAt (deriv g) (gSecond a) a := by
  have h : deriv g =ᶠ[𝓝 a] gPrime := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with _ hb
    exact (hasDeriv_g hb).deriv
  exact (hasDeriv_gPrime ha).congr_of_eventuallyEq h

private theorem derivative_g_third : deriv g (1/3)=0 := by
  rw [(hasDeriv_g (show (1/3:ℝ)∈Ioo 0 (1/2) by constructor <;> norm_num)).deriv]
  unfold gPrime
  rw [show (1:ℝ)-2*(1/3)=1/3 by norm_num,sub_self]

theorem g_second_formula {a : ℝ} (ha : a∈Ioo 0 (1/3)) :
    deriv^[2] g a = (2*((K0-1)+(1-2*K0)*a))/(a*(1-a)*(1-2*a)) := by
  have h : a∈Ioo 0 (1/2) := ⟨ha.1,by linarith only [ha.2]⟩
  change deriv (deriv g) a=_
  rw [(hasDeriv_deriv_g h).deriv]
  unfold gSecond
  rw [show (1:ℝ)-(1-2*a)=2*a by ring]
  have hc : (1:ℝ)-a≠0 := by linarith only [ha.2]
  have hf : (1:ℝ)-2*a≠0 := by linarith only [ha.2]
  field_simp [ha.1.ne',hc,hf]
  ring

private theorem g_second_pos_on_left {a : ℝ} (ha : a∈Ioo 0 gamma) : 0<deriv^[2] g a := by
  have h : a∈Ioo 0 (1/3) := ⟨ha.1,ha.2.trans gamma_bounds.2⟩
  rw [g_second_formula h]
  have hi : a*(2*K0-1)<K0-1 := (lt_div_iff₀ denominator_pos).mp ha.2
  refine div_pos (by nlinarith only [hi]) ?_
  exact mul_pos (mul_pos h.1 (by linarith only [h.2])) (by linarith only [h.2])

private theorem g_second_neg_on_right {a : ℝ} (ha : a∈Ioo gamma (1/3)) : deriv^[2] g a<0 := by
  have h : a∈Ioo 0 (1/3) := ⟨gamma_bounds.1.trans ha.1,ha.2⟩
  rw [g_second_formula h]
  have hi : K0-1<a*(2*K0-1) := (div_lt_iff₀ denominator_pos).mp ha.1
  refine div_neg_of_neg_of_pos (by nlinarith only [hi]) ?_
  exact mul_pos (mul_pos h.1 (by linarith only [h.2])) (by linarith only [h.2])

private theorem right_inside {x : ℝ} (h : x∈Icc gamma (1/3)) : x∈Ioo 0 (1/2) :=
  ⟨gamma_bounds.1.trans_le h.1,h.2.trans_lt (by norm_num)⟩

private theorem g'_right_antitone : AntitoneOn (deriv g) (Icc gamma (1/3)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro x hx
    exact (hasDeriv_deriv_g (right_inside hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDeriv_deriv_g (right_inside (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (g_second_neg_on_right hx).le

private theorem g_right_mono : MonotoneOn g (Icc gamma (1/3)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_g.continuousOn
  · intro x hx
    exact (hasDeriv_g (right_inside (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have h : x∈Icc gamma (1/3) := interior_subset hx
    have hd := g'_right_antitone h ⟨gamma_bounds.2.le,le_rfl⟩ h.2
    rwa [derivative_g_third] at hd

private theorem g_left_convex : ConvexOn ℝ (Icc 0 gamma) g := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) continuous_g.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDeriv_g ⟨hx.1,hx.2.trans (gamma_bounds.2.trans (by norm_num))⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDeriv_deriv_g ⟨hx.1,hx.2.trans (gamma_bounds.2.trans (by norm_num))⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (g_second_pos_on_left hx).le

/-- The exact two-equal-coordinate profile in the three-colour case. -/
theorem two_equal_profile_nonpos {a : ℝ} (ha : a∈Icc 0 (1/3)) : g a≤0 := by
  have hg : g gamma≤0 := by
    have h := g_right_mono ⟨le_rfl,gamma_bounds.2.le⟩ ⟨gamma_bounds.2.le,le_rfl⟩ gamma_bounds.2.le
    rwa [g_third] at h
  by_cases hl : a≤gamma
  · let v := a/gamma
    have hv : 0≤v := div_nonneg ha.1 gamma_bounds.1.le
    have hu : 0≤1-v := sub_nonneg.mpr ((div_le_one gamma_bounds.1).mpr hl)
    have hvEq : v*gamma=a := by
      dsimp [v]
      exact div_mul_cancel₀ _ gamma_bounds.1.ne'
    have hh := g_left_convex.2 ⟨le_rfl,gamma_bounds.1.le⟩ ⟨gamma_bounds.1.le,le_rfl⟩
      hu hv (by ring : 1-v+v=1)
    simp only [smul_eq_mul,hvEq,g_zero,mul_zero,zero_add] at hh
    exact hh.trans (mul_nonpos_of_nonneg_of_nonpos hv hg)
  · have hh := g_right_mono ⟨(le_of_lt (not_le.mp hl)),ha.2⟩ ⟨gamma_bounds.2.le,le_rfl⟩ ha.2
    rwa [g_third] at hh

#print axioms g_second_formula
#print axioms two_equal_profile_nonpos
end
end MFS.OddWheelThreeChoiceAnalytic
