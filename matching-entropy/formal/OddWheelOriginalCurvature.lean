import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Entire original odd-wheel scalar barrier L24–28; old UID
53e191c699d3546c5b9b. No interior maximum, boundary gluing or main theorem. -/
namespace MFS.OddWheelCurvature
open Set Filter
open scoped Topology
noncomputable section

def K0 : ℝ := Real.log 3/(2*Real.log (3/2))
def phi (z : ℝ) : ℝ := Real.negMulLog z - K0*Real.negMulLog (1-z)
def z0 : ℝ := 1/(1+K0)
def dphi (z : ℝ) : ℝ := -Real.log z - 1 - K0*(Real.log (1-z)+1)

private theorem logThreeHalves_pos : 0<Real.log (3/2:ℝ) :=
  Real.log_pos (by norm_num)

theorem K0_bounds : 1<K0 ∧ K0<2 := by
  have hd : 0<2*Real.log (3/2:ℝ) := mul_pos (by norm_num) logThreeHalves_pos
  have h1 := Real.log_lt_log
    (show 0<(3/2:ℝ)^2 by norm_num) (show (3/2:ℝ)^2<3 by norm_num)
  have h2 := Real.log_lt_log (by norm_num : 0<(3:ℝ))
    (show (3:ℝ)<(3/2)^4 by norm_num)
  rw [Real.log_pow] at h1 h2
  norm_num at h1 h2
  unfold K0
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith only [h1]),
    (div_lt_iff₀ hd).mpr (by linarith only [h2])⟩

private theorem oneAdd_pos : 0<1+K0 := by linarith only [K0_bounds.1]

theorem z0_bounds : (1:ℝ)/3<z0 ∧ z0<1 := by
  unfold z0
  exact ⟨(lt_div_iff₀ oneAdd_pos).mpr (by linarith only [K0_bounds.2]),
    (div_lt_iff₀ oneAdd_pos).mpr (by linarith only [K0_bounds.1])⟩

@[simp] theorem phi_zero : phi 0=0 := by simp [phi]
@[simp] theorem phi_one : phi 1=0 := by simp [phi]

theorem phi_third : phi (1/3)=0 := by
  have h1 : (1/3:ℝ)=(3:ℝ)⁻¹ := by norm_num
  have h2 : (1:ℝ)-1/3=(3/2:ℝ)⁻¹ := by norm_num
  unfold phi K0
  rw [h2,h1]
  simp only [Real.negMulLog,Real.log_inv]
  field_simp [logThreeHalves_pos.ne']
  ring

theorem continuous_phi : Continuous phi :=
  Real.continuous_negMulLog.sub (continuous_const.mul
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)))

private theorem hasDerivAt_reflect (x : ℝ) : HasDerivAt (fun z : ℝ=>1-z) (-1:ℝ) x := by
  simpa using! (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)

theorem phi_hasDerivAt {x : ℝ} (hx : x∈Ioo 0 1) : HasDerivAt phi (dphi x) x := by
  have h1 := Real.hasDerivAt_negMulLog hx.1.ne'
  have h2 := (Real.hasDerivAt_negMulLog (sub_pos.mpr hx.2).ne').comp x
    (hasDerivAt_reflect x)
  convert h1.sub (h2.const_mul K0) using 1 <;> try rfl
  unfold dphi
  ring

private theorem dphi_hasDerivAt {x : ℝ} (hx : x∈Ioo 0 1) :
    HasDerivAt dphi (-(1/x)+K0/(1-x)) x := by
  have h1 := (Real.hasDerivAt_log hx.1.ne').neg
  have h2 := (hasDerivAt_reflect x).log (sub_pos.mpr hx.2).ne'
  convert (h1.sub_const 1).sub ((h2.add_const 1).const_mul K0) using 1 <;> try rfl
  simp only [div_eq_mul_inv,one_mul]
  ring

private theorem deriv_phi_hasDerivAt {x : ℝ} (hx : x∈Ioo 0 1) :
    HasDerivAt (deriv phi) (-(1/x)+K0/(1-x)) x := by
  have he : deriv phi =ᶠ[𝓝 x] dphi := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with _ hy
    exact (phi_hasDerivAt hy).deriv
  exact (dphi_hasDerivAt hx).congr_of_eventuallyEq he

theorem phi_actual_second {x : ℝ} (hx : x∈Ioo 0 1) :
    deriv^[2] phi x = -(1/x)+K0/(1-x) :=
  (deriv_phi_hasDerivAt hx).deriv

private theorem second_factor {x : ℝ} (hx : x∈Ioo 0 1) :
    deriv^[2] phi x = ((1+K0)*x-1)/(x*(1-x)) := by
  rw [phi_actual_second hx]
  field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne']
  ring

theorem phi_second_neg {x : ℝ} (hx : x∈Ioo 0 1) (hz : x<z0) :
    deriv^[2] phi x<0 := by
  rw [second_factor hx]
  have h : x*(1+K0)<1 := (lt_div_iff₀ oneAdd_pos).mp hz
  exact div_neg_of_neg_of_pos (by linarith only [h]) (mul_pos hx.1 (sub_pos.mpr hx.2))

theorem phi_second_pos {x : ℝ} (hx : x∈Ioo 0 1) (hz : z0<x) :
    0<deriv^[2] phi x := by
  rw [second_factor hx]
  have h : 1<x*(1+K0) := (div_lt_iff₀ oneAdd_pos).mp hz
  exact div_pos (by linarith only [h]) (mul_pos hx.1 (sub_pos.mpr hx.2))

private theorem concave_to_third : StrictConcaveOn ℝ (Icc 0 (1/3)) phi := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) continuous_phi.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  exact phi_second_neg ⟨hx.1,hx.2.trans (by norm_num)⟩ (hx.2.trans z0_bounds.1)

theorem phi_deriv_third_neg : deriv phi (1/3)<0 := by
  have h1 : (0:ℝ)∈Icc 0 (1/3) := by constructor <;> norm_num
  have h2 : (1/3:ℝ)∈Icc 0 (1/3) := by constructor <;> norm_num
  have hh := concave_to_third.2 h1 h2 (by norm_num : (0:ℝ)≠1/3)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  have hmid : (0:ℝ)<phi (1/6) := by norm_num [smul_eq_mul,phi_third] at hh ⊢; exact hh
  have hs := concave_to_third.concaveOn.deriv_le_slope
    (show (1/6:ℝ)∈Icc 0 (1/3) by constructor <;> norm_num)
    h2 (by norm_num : (1/6:ℝ)<1/3)
    (phi_hasDerivAt (show (1/3:ℝ)∈Ioo 0 1 by constructor <;> norm_num)).differentiableAt
  apply hs.trans_lt
  rw [slope_def_field,phi_third]
  exact div_neg_of_neg_of_pos (by linarith only [hmid]) (by norm_num)

private theorem inside_third_inflection {x : ℝ} (hx : x ∈ Icc (1/3) z0) : x∈Ioo 0 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hx.1,hx.2.trans_lt z0_bounds.2⟩

private theorem deriv_antitone_from_third : AntitoneOn (deriv phi) (Icc (1/3) z0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro x hx
    exact (deriv_phi_hasDerivAt (inside_third_inflection hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (deriv_phi_hasDerivAt (inside_third_inflection (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (phi_second_neg ⟨lt_trans (by norm_num) hx.1,hx.2.trans z0_bounds.2⟩ hx.2).le

theorem phi_strictAnti_to_inflection : StrictAntiOn phi (Icc (1/3) z0) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_phi.continuousOn
  intro x hx
  have him : x∈Icc (1/3) z0 := interior_subset hx
  exact (deriv_antitone_from_third ⟨le_rfl,z0_bounds.1.le⟩ him him.1).trans_lt phi_deriv_third_neg

private theorem phi_at_inflection_neg : phi z0<0 := by
  have h := phi_strictAnti_to_inflection ⟨le_rfl,z0_bounds.1.le⟩
    ⟨z0_bounds.1.le,le_rfl⟩ z0_bounds.1
  rwa [phi_third] at h

theorem phi_convex_after_inflection : ConvexOn ℝ (Icc z0 1) phi := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) continuous_phi.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hp : 0<x := (lt_trans (by norm_num) z0_bounds.1).trans hx.1
    exact (phi_hasDerivAt ⟨hp,hx.2⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hp : 0<x := (lt_trans (by norm_num) z0_bounds.1).trans hx.1
    exact (deriv_phi_hasDerivAt ⟨hp,hx.2⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hp : 0<x := (lt_trans (by norm_num) z0_bounds.1).trans hx.1
    exact (phi_second_pos ⟨hp,hx.2⟩ hx.1).le

theorem phi_nonpos_from_third {x : ℝ} (hx : x∈Icc (1/3) 1) : phi x≤0 := by
  by_cases hl : x≤z0
  · have h := phi_strictAnti_to_inflection.antitoneOn ⟨le_rfl,z0_bounds.1.le⟩
      ⟨hx.1,hl⟩ hx.1
    rwa [phi_third] at h
  · have hm : z0≤x := le_of_lt (not_le.mp hl)
    have hp := sub_pos.mpr z0_bounds.2
    let u : ℝ := (1-x)/(1-z0)
    let v : ℝ := (x-z0)/(1-z0)
    have hu : 0≤u := div_nonneg (sub_nonneg.mpr hx.2) hp.le
    have hv : 0≤v := div_nonneg (sub_nonneg.mpr hm) hp.le
    have huv : u+v=1 := by dsimp [u,v]; field_simp [hp.ne']; ring
    have he : u*z0+v*1=x := by dsimp [u,v]; field_simp [hp.ne']; ring
    have hh := phi_convex_after_inflection.2
      ⟨le_rfl,z0_bounds.2.le⟩ ⟨z0_bounds.2.le,le_rfl⟩ hu hv huv
    simp only [smul_eq_mul,he,phi_one,mul_zero,add_zero] at hh
    exact hh.trans (mul_nonpos_of_nonneg_of_nonpos hu phi_at_inflection_neg.le)

theorem original_L24_L28 :
    (1<K0 ∧ K0<2) ∧ phi 0=0 ∧ phi (1/3)=0 ∧ phi 1=0 ∧
    (∀x∈Ioo 0 1,deriv^[2] phi x= -(1/x)+K0/(1-x)) ∧
    ((1:ℝ)/3<z0 ∧ z0<1) ∧
    (∀x∈Ioo 0 z0,deriv^[2] phi x<0) ∧
    (∀x∈Ioo z0 1,0<deriv^[2] phi x) ∧
    deriv phi (1/3)<0 ∧ StrictAntiOn phi (Icc (1/3) z0) ∧
    ConvexOn ℝ (Icc z0 1) phi ∧
    (∀x∈Icc (1/3) 1,phi x≤0) := by
  exact ⟨K0_bounds,phi_zero,phi_third,phi_one,(fun _ hx=>phi_actual_second hx),z0_bounds,
    (fun _ hx=>phi_second_neg ⟨hx.1,hx.2.trans z0_bounds.2⟩ hx.2),
    (fun _ hx=>phi_second_pos ⟨(lt_trans (by norm_num) z0_bounds.1).trans hx.1,hx.2⟩ hx.1),
    phi_deriv_third_neg,phi_strictAnti_to_inflection,phi_convex_after_inflection,
    (fun _ hx=>phi_nonpos_from_third hx)⟩

#print axioms phi_actual_second
#print axioms phi_deriv_third_neg
#print axioms phi_nonpos_from_third
#print axioms original_L24_L28
end
end MFS.OddWheelCurvature

namespace MFS.OddWheelCurvature
open Set
/-- Exact old private calculation exposed solely as an import bridge. -/
theorem actual_second_hasDerivAt {x : ℝ} (hx : x∈Ioo 0 1) :
    HasDerivAt (deriv phi) (-(1/x)+K0/(1-x)) x := deriv_phi_hasDerivAt hx
end MFS.OddWheelCurvature
