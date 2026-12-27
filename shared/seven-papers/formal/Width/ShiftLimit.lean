import Width.CompressedStationary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

namespace Width

variable {Y : Type*} [TopologicalSpace Y]
  [MeasurableSpace (ℤ → Y)] [BorelSpace (ℤ → Y)]

noncomputable def shiftAverage (k : ℕ) (hk : 0 < k) (p : ℤ → Y) (t : ℤ)
    (f : (ℤ → Y) →ᵇ ℝ) : ℝ :=
  ∫ x, f (shiftPath t x) ∂(empirical k hk (fun j => shiftPath (j : ℤ) p) : Measure _)

theorem shiftAverage_formula (k : ℕ) (hk : 0 < k) (p : ℤ → Y) (t : ℤ)
    (f : (ℤ → Y) →ᵇ ℝ) :
    shiftAverage k hk p t f = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, f (shiftPath (j+t) p) := by
  let g := f.compContinuous ⟨shiftPath t, continuous_shiftPath t⟩
  have hcomp (j : ℕ) : shiftPath t (shiftPath (j : ℤ) p) = shiftPath (j+t) p := by
    funext i
    simp only [shiftPath]; congr 1; omega
  simpa only [shiftAverage, g, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk, hcomp] using empirical_integral k hk (fun j => shiftPath (j : ℤ) p) g

theorem shiftAverage_step (k : ℕ) (hk : 0 < k) (p : ℤ → Y) (t : ℤ)
    (f : (ℤ → Y) →ᵇ ℝ) :
    shiftAverage k hk p (t+1) f - shiftAverage k hk p t f =
      (k : ℝ)⁻¹ * (f (shiftPath (k+t) p) - f (shiftPath t p)) := by
  rw [shiftAverage_formula, shiftAverage_formula, ← mul_sub]
  congr 1
  let g : ℕ → ℝ := fun j => f (shiftPath (j+t) p)
  have he (j : ℕ) : f (shiftPath (j+(t+1)) p) = g (j+1) := by
    simp [g]; congr 2 <;> omega
  simp only [he]
  have hsum :
      (∑ j ∈ Finset.range k, g (j+1)) + g 0 = (∑ j ∈ Finset.range k, g j) + g k := by
    exact (Finset.sum_range_succ' g k).symm.trans (Finset.sum_range_succ g k)
  have hh : (∑ j ∈ Finset.range k, g (j+1)) - (∑ j ∈ Finset.range k, g j) = g k - g 0 := by linarith
  simpa only [g, Nat.cast_zero, zero_add, Nat.cast_succ, add_assoc, add_comm 1] using hh

theorem shiftAverage_differences_vanish {N : Type*} {F : Filter N}
    (k : N → ℕ) (hk : ∀ i, 0 < k i) (hkInf : Tendsto k F atTop)
    (p : N → ℤ → Y) (f : (ℤ → Y) →ᵇ ℝ) (t : ℤ) :
    Tendsto (fun i => shiftAverage (k i) (hk i) (p i) t f -
      shiftAverage (k i) (hk i) (p i) 0 f) F (𝓝 0) := by
  let J : ℤ → N → ℝ := fun t i => shiftAverage (k i) (hk i) (p i) t f
  have hstep (s : ℤ) : Tendsto (fun i => J (s+1) i - J s i) F (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => (k i : ℝ)⁻¹ * (2 * ‖f‖))
    · intro i
      have hi : 0 ≤ (k i : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      simp only [J, shiftAverage_step, norm_mul, Real.norm_eq_abs (↑(k i) : ℝ)⁻¹,
        abs_of_nonneg hi]
      apply mul_le_mul_of_nonneg_left _ hi
      calc
        _ ≤ ‖f (shiftPath ((k i : ℤ)+s) (p i))‖ + ‖f (shiftPath s (p i))‖ := norm_sub_le _ _
        _ ≤ _ := by
          have h₁ := f.norm_coe_le_norm (shiftPath ((k i : ℤ)+s) (p i))
          have h₂ := f.norm_coe_le_norm (shiftPath s (p i))
          linarith
    · simpa only [zero_mul, Function.comp_apply] using
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hkInf)).mul_const (2 * ‖f‖))
  change Tendsto (fun i => J t i - J 0 i) F (𝓝 0)
  induction t using Int.induction_on with
  | zero => simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : N => (0 : ℝ)) F (𝓝 0))
  | succ t ih =>
    convert (hstep t).add ih using 1
    · ext i
      simp
    · simp
  | pred t ih =>
    convert ih.sub (hstep (-(t : ℤ)-1)) using 1
    · ext i
      rw [show (-(t : ℤ)-1)+1 = -(t : ℤ) by omega]
      ring
    · simp

/-- Positive mean-density compression has an exact stationary limit when
    its empirical mean recurrence error tends to zero. -/
theorem compressed_exact_law {L X N : Type*}
    [TopologicalSpace L] [DiscreteTopology L] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace (ℤ → L × X)] [BorelSpace (ℤ → L × X)]
    [HasOuterApproxClosed (ℤ → L × X)]
    (F : Filter N) [NeBot F]
    (length : L → ℕ) (hfinite : ∀ B, Set.Finite {l : L | length l ≤ B})
    (k : N → ℕ) (hk : ∀ i, 0 < k i) (hkInf : Tendsto k F atTop)
    (p : N → ℤ → L × X) (fill bound : ℕ)
    (hfill : ∀ i j, ¬ (0 ≤ j ∧ j < (k i : ℤ)) → length (p i j).1 ≤ fill)
    (hmean : ∀ i, ∑ j ∈ Finset.range (k i), length (p i (j : ℤ)).1 ≤ bound * k i)
    (g : (ℤ → L × X) →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (hloss : Tendsto (fun i => (k i : ℝ)⁻¹ * ∑ j ∈ Finset.range (k i),
      g (shiftPath (j : ℤ) (p i))) F (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (ℤ → L × X),
      (∀ t, MeasurePreserving (shiftPath t) ν.toMeasure ν.toMeasure) ∧
      ∀ᵐ x ∂ν.toMeasure, ∀ t : ℤ, g (shiftPath t x) = 0 := by
  let μ := fun i => empirical (k i) (hk i) (fun j => shiftPath (j : ℤ) (p i))
  have hc := compressed_empirical_compact length hfinite k hk p fill bound hfill hmean
  refine stationary_exact_of_approx μ F hc shiftPath continuous_shiftPath g hg ?_ ?_
  · intro t f
    have hz (x : ℤ → L × X) : shiftPath 0 x = x := by funext j; simp [shiftPath]
    simpa only [shiftAverage, μ, hz] using shiftAverage_differences_vanish k hk hkInf p f t
  · simp only [μ, empirical_integral]
    exact hloss

end Width






