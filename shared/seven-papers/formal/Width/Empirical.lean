import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open scoped ENNReal BigOperators BoundedContinuousFunction

open MeasureTheory Set

namespace Width

variable {X : Type*} [MeasurableSpace X]

/-- The empirical law counts repeated sample points with multiplicity. -/
noncomputable def empirical (n : ℕ) (hn : 0 < n) (p : ℕ → X) : ProbabilityMeasure X :=
  ⟨(n : ℝ≥0∞)⁻¹ • Measure.sum (fun j : Fin n => Measure.dirac (p j.val)), by
    constructor
    simp [ENNReal.inv_mul_cancel,
      show (n : ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne']⟩

theorem empirical_apply (n : ℕ) (hn : 0 < n) (p : ℕ → X)
    (E : Set X) (hE : MeasurableSet E) [DecidablePred (fun j => p j ∈ E)] :
    (empirical n hn p : Measure X) E =
      (n : ℝ≥0∞)⁻¹ * ((Finset.range n).filter (fun j => p j ∈ E)).card := by
  change ((n : ℝ≥0∞)⁻¹ • Measure.sum (fun j : Fin n => Measure.dirac (p j.val))) E = _
  simp only [smul_apply, smul_eq_mul,
    Measure.sum_apply _ hE, tsum_fintype, Measure.dirac_apply' _ hE, Set.indicator_apply, Pi.one_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => if p j ∈ E then (1 : ℝ≥0∞) else 0) n]
  simp [Finset.sum_boole]

variable [TopologicalSpace X] [BorelSpace X]

theorem empirical_integral (n : ℕ) (hn : 0 < n) (p : ℕ → X) (f : X →ᵇ ℝ) :
    (∫ x, f x ∂(empirical n hn p : Measure X)) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (p j) := by
  let μ := Measure.sum (fun j : Fin n => Measure.dirac (p j.val))
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  change (∫ x, f x ∂((n : ℝ≥0∞)⁻¹ • μ)) = _
  rw [integral_smul_measure, integral_sum_measure (f.integrable μ)]
  simp [integral_dirac' _ _ f.continuous.measurable.stronglyMeasurable, hn.ne']
  exact Fin.sum_univ_eq_sum_range (fun j => f (p j)) n

/-- Shifting the sample one step changes only the two boundary terms. -/
theorem empirical_shift_difference (n : ℕ) (hn : 0 < n) (p : ℤ → X) (f : X →ᵇ ℝ) :
    (∫ x, f x ∂(empirical n hn (fun j => p ((j : ℤ)+1)) : Measure X)) -
      (∫ x, f x ∂(empirical n hn (fun j => p (j : ℤ)) : Measure X)) =
      (n : ℝ)⁻¹ * (f (p n) - f (p 0)) := by
  rw [empirical_integral, empirical_integral, ← mul_sub]
  congr 1
  simp only [← Int.natCast_succ]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

end Width



