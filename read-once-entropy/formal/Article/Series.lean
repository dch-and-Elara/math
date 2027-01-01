import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A continuous antiderivative for twice the log difference divided
by its argument. The boundary value is obtained from the Basel sum. -/
namespace ReadOnce
open Real Filter Set Topology
noncomputable section
set_option maxHeartbeats 980000

def cap : ℝ := π^2/2
def weight (j : ℕ) : ℝ := 4 / (2*(j:ℝ)+1)^2
def term (j : ℕ) (x : ℝ) := weight j * x^(2*j+1)
def series (x : ℝ) := ∑' j, term j x
def term' (j : ℕ) (x : ℝ) := 4 / (2*(j:ℝ)+1) * x^(2*j)
def diffLog (x : ℝ) := log (1+x) - log (1-x)

theorem basel : HasSum weight cap := by
  let f := fun n : ℕ => 1 / (n:ℝ)^2
  have e : HasSum (fun k => f (2*k)) ((1/4)*(π^2/6)) := by
    convert hasSum_zeta_two.mul_left (1/4) using 1
    funext k
    simp only [f,Nat.cast_mul,Nat.cast_ofNat,mul_pow,div_eq_mul_inv,mul_inv]
    ring
  have h : Summable (fun k => f (2*k+1)) :=
    (show Summable f from hasSum_zeta_two.summable).comp_injective
      (i:=fun k => 2*k+1) (fun _ _ h => by dsimp only at h;omega)
  have eq := (HasSum.even_add_odd (f:=f) e h.hasSum).unique hasSum_zeta_two
  convert h.hasSum.mul_left 4 using 1
  · funext k
    simp [f,weight,div_eq_mul_inv]
  unfold cap
  linarith

theorem countable {x : ℝ} (hx : |x| ≤ 1) (j : ℕ) : ‖term j x‖ ≤ weight j := by
  have hn : 0 ≤ weight j := by unfold weight;positivity
  rw [term,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (pow_le_one₀ (abs_nonneg _) hx)

theorem continuous_series : ContinuousOn series (Icc 0 1) := by
  apply continuousOn_tsum (f:=term) _ basel.summable
  · exact fun j _ h => countable (by rw [abs_of_nonneg h.1];exact h.2) j
  · intro j;unfold term;fun_prop

@[simp] theorem series_zero : series 0 = 0 := by simp [series,term]
@[simp] theorem series_one : series 1 = cap := by simpa [series,term] using basel.tsum_eq

theorem derivative_term (j : ℕ) (x : ℝ) : HasDerivAt (term j) (term' j x) x := by
  convert (hasDerivAt_pow (2*j+1) x).const_mul (weight j) using 1
  · rfl
  unfold term' weight
  push_cast
  field_simp

theorem derivative_series {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt series (2 * diffLog x / x) x := by
  let r := (1+x)/2
  have hr : x < r := by unfold r;linarith
  have r1 : r < 1 := by unfold r;linarith
  have rp := hx.trans hr
  have hs := hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hx] : |x| < 1)
  have sm : HasSum (fun j => term' j x) (2 * diffLog x / x) := by
    convert hs.mul_left (2/x) using 1
    · funext j
      unfold term'
      rw [pow_succ]
      field_simp
      ring
    unfold diffLog
    ring
  have major : Summable (fun j : ℕ => (4:ℝ)*r^j) :=
    (summable_geometric_of_lt_one rp.le r1).mul_left _
  have bound (j : ℕ) (y) (hy : y ∈ Ioo 0 r) : ‖term' j y‖ ≤ (4:ℝ)*r^j := by
    have yp : 0 < y := hy.1
    rw [term',Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply mul_le_mul _ _ (by positivity) (by norm_num)
    · exact div_le_self (by norm_num) (by simp)
    · exact (pow_le_pow_left₀ yp.le hy.2.le _).trans
        (pow_le_pow_of_le_one rp.le r1.le (by omega))
  have ha := (basel.summable.of_norm_bounded (countable (abs_le.mpr ⟨by linarith,h1.le⟩ : |x|≤1)))
  have H := hasDerivAt_tsum_of_isPreconnected (g:=term) (g':=term') major isOpen_Ioo
    isPreconnected_Ioo (fun j y _ => derivative_term j y) bound ⟨hx,hr⟩ ha ⟨hx,hr⟩
  rwa [sm.tsum_eq] at H

end
end ReadOnce
