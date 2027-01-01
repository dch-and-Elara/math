import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Original scalar F and B curvature on strict fractional coordinates. -/
namespace MFS.MatroidEntropyGeneral
open Filter
open scoped Topology
noncomputable section

def entryF (x : ℝ) := -x*Real.log x

def entryB (x : ℝ) := entryF (1-x)

theorem entryF_hasDerivAt {t : ℝ} (ht : 0<t) :
    HasDerivAt entryF (-Real.log t-1) t := by
  have h := (((hasDerivAt_id t).neg).mul (Real.hasDerivAt_log ht.ne'))
  have hEq : -1*Real.log t + -t*t⁻¹ = -Real.log t-1 := by
    rw [neg_mul,neg_mul,mul_inv_cancel₀ ht.ne',one_mul,sub_eq_add_neg]
  convert h using 1 <;> try rfl
  · exact hEq.symm

theorem entryB_hasDerivAt {t : ℝ} (ht : t<1) :
    HasDerivAt entryB (Real.log (1-t)+1) t := by
  have hin : HasDerivAt (fun x : ℝ=>1-x) (-1) t := by
    simpa only [zero_sub] using! (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have h := (entryF_hasDerivAt (sub_pos.mpr ht)).comp t hin
  convert h using 1 <;> try rfl
  ring

theorem entryF_second_hasDerivAt {t : ℝ} (ht : 0<t) :
    HasDerivAt (deriv entryF) (-t⁻¹) t := by
  have h := ((Real.hasDerivAt_log ht.ne').neg).sub_const 1
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (entryF_hasDerivAt hu).deriv

theorem entryB_second_hasDerivAt {t : ℝ} (ht : t<1) :
    HasDerivAt (deriv entryB) (-(1-t)⁻¹) t := by
  have hh : HasDerivAt (fun x : ℝ=>1-x) (-1) t := by
    simpa only [zero_sub] using! (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have h := ((Real.hasDerivAt_log (sub_pos.mpr ht).ne').comp t hh).add_const 1
  have he : (1-t)⁻¹ * -1 = -(1-t)⁻¹ := by ring
  change HasDerivAt (fun x : ℝ=>Real.log (1-x)+1) ((1-t)⁻¹ * -1) t at h
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with u hu
  exact (entryB_hasDerivAt hu).deriv

theorem entry_fractional_variance_curvatures {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    t*(1-t)*deriv (deriv entryF) t=t-1 ∧
    t*(1-t)*deriv (deriv entryB) t= -t := by
  rw [(entryF_second_hasDerivAt h0).deriv,(entryB_second_hasDerivAt h1).deriv]
  have h1' : 1-t≠0 := (sub_pos.mpr h1).ne'
  constructor
  · calc
      _ = -(t*t⁻¹)*(1-t) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h0.ne']; ring
  · calc
      _ = -t*((1-t)*(1-t)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h1',mul_one]

#print axioms entryF_second_hasDerivAt
#print axioms entryB_second_hasDerivAt
#print axioms entry_fractional_variance_curvatures
end
end MFS.MatroidEntropyGeneral
