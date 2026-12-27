import Network.DecoderOnly
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

/-- The fixed curved source in §6.4, with the parameter in the first coordinate. -/
noncomputable def formatCurve {m : ℕ} (lam : Fin m → ℝ) (t : ℝ) : Block (m+1) :=
  Fin.cases t (fun i => Real.exp (lam i * t))

@[simp] theorem formatCurve_parameter {m : ℕ} (lam : Fin m → ℝ) (t : ℝ) :
    formatCurve lam t 0 = t := rfl

theorem formatCurve_distance_lower {m : ℕ} (lam : Fin m → ℝ) (t u : ℝ) :
    dist t u ≤ dist (formatCurve lam t) (formatCurve lam u) :=
  dist_le_pi_dist (formatCurve lam t) (formatCurve lam u) 0

/-- One literal wire coordinate per vector symbol. The encoder is raw
    coordinate projection and the decoder evaluates the fixed curve. -/
noncomputable def formatCurveCode {m : ℕ} (lam : Fin m → ℝ) (d : ℕ) :
    IndexCode (fun _ : Fin 1 => ∅) (d*(m+1)) d ℝ ℝ :=
  ⟨fun x k => x 0 (finProdFinEquiv (k, 0)), fun _ z k =>
    let p := finProdFinEquiv.symm k
    formatCurve lam (z.1 p.1) p.2⟩

theorem formatCurveCode_exact {m d : ℕ} (lam : Fin m → ℝ) (t : Block d) :
    let x : Fin 1 → Block (d*(m+1)) :=
      fun _ k => let p := finProdFinEquiv.symm k; formatCurve lam (t p.1) p.2
    ∀ i, (formatCurveCode lam d).decode i ((formatCurveCode lam d).send x, fun j => x j) = x i := by
  intro x i
  funext k
  change formatCurve lam (x 0 (finProdFinEquiv ((finProdFinEquiv.symm k).1, 0)))
      (finProdFinEquiv.symm k).2 = _
  simp only [x, Equiv.symm_apply_apply, formatCurve_parameter]

theorem formatCurveCode_rate {m d : ℕ} (hd : 0 < d) :
    (d : ℝ) / ((d*(m+1) : ℕ) : ℝ) = 1 / ((m : ℝ) + 1) := by
  push_cast
  field_simp

/-- A non-identically-zero real analytic function annihilates only a finite
    parameter set on any compact interval (or compact subset of the line). -/
theorem format_analytic_finite_zeros {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hn : ∃ x, f x ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ {x | f x = 0}).Finite := by
  by_contra! hi
  obtain ⟨z, _, hz⟩ := hi.exists_accPt_of_subset_isCompact hK inter_subset_left
  have hfreq : ∃ᶠ x in 𝓝[≠] z, f x = 0 := by
    have hz' := accPt_iff_frequently_nhdsNE.mp hz
    exact hz'.mono fun x hx => hx.2
  have han : AnalyticOnNhd ℝ f univ := fun x _ => hf x
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) hfreq
  exact hn.elim fun x hx => hx (hzero (mem_univ x))

theorem format_analytic_zero_mass (μ : Measure ℝ) [NullSingletonClass μ]
    {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hn : ∃ x, f x ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    μ (K ∩ {x | f x = 0}) = 0 :=
  (format_analytic_finite_zeros hf hn hK).countable.measure_zero μ

#print axioms Network.formatCurveCode_exact
#print axioms Network.format_analytic_zero_mass

end Network
