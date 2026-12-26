import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Journal.Zonal3

open scoped BigOperators

noncomputable def legPolynomial : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, t, _ => t
  | 2, t, r => 3 * t ^ 2 - r
  | 3, t, r => 5 * t ^ 3 - 3 * r * t
  | 4, t, r => 35 * t ^ 4 - 30 * r * t ^ 2 + 3 * r ^ 2
  | _, _, _ => 0

/-- The unnormalized three-dimensional zonal polynomials in the three point variables. -/
noncomputable def leg (k : ℕ) (u v w : ℝ) : ℝ :=
  legPolynomial k (w - u * v) ((1 - u ^ 2) * (1 - v ^ 2))

abbrev Triple := ℝ × ℝ × ℝ

noncomputable def dot (p q : Triple) : ℝ :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

private noncomputable def sqRadius (p : Triple) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

private structure Feature where
  weight : ℝ
  nonneg : 0 ≤ weight
  eval : Triple → ℝ

private def pair (weight : ℝ) (hw : 0 ≤ weight) (f g : Triple → ℝ) : List Feature :=
  [⟨weight, hw, f⟩, ⟨weight, hw, g⟩]

private noncomputable def re₂ (p : Triple) : ℝ := p.1 ^ 2 - p.2.1 ^ 2
private noncomputable def im₂ (p : Triple) : ℝ := 2 * p.1 * p.2.1
private noncomputable def re₃ (p : Triple) : ℝ := p.1 ^ 3 - 3 * p.1 * p.2.1 ^ 2
private noncomputable def im₃ (p : Triple) : ℝ := 3 * p.1 ^ 2 * p.2.1 - p.2.1 ^ 3
private noncomputable def re₄ (p : Triple) : ℝ := p.1 ^ 4 - 6 * p.1 ^ 2 * p.2.1 ^ 2 + p.2.1 ^ 4
private noncomputable def im₄ (p : Triple) : ℝ := 4 * p.1 ^ 3 * p.2.1 - 4 * p.1 * p.2.1 ^ 3

/-- Real homogeneous spherical harmonics with their positive Gram weights.
Their required normalization is checked by the polynomial identities below. -/
private noncomputable def features : ℕ → List Feature
  | 0 => [⟨1, by norm_num, fun _ => 1⟩]
  | 1 => [⟨1, by norm_num, (·.1)⟩, ⟨1, by norm_num, (·.2.1)⟩, ⟨1, by norm_num, (·.2.2)⟩]
  | 2 =>
      ⟨1 / 2, by norm_num, fun p => 3 * p.2.2 ^ 2 - sqRadius p⟩ ::
        (pair 6 (by norm_num) (fun p => p.1 * p.2.2) (fun p => p.2.1 * p.2.2) ++
          pair (3 / 2) (by norm_num) re₂ im₂)
  | 3 =>
      ⟨1 / 2, by norm_num, fun p => 5 * p.2.2 ^ 3 - 3 * sqRadius p * p.2.2⟩ ::
        (pair (3 / 4) (by norm_num)
          (fun p => p.1 * (5 * p.2.2 ^ 2 - sqRadius p))
          (fun p => p.2.1 * (5 * p.2.2 ^ 2 - sqRadius p)) ++
          pair (15 / 2) (by norm_num) (fun p => p.2.2 * re₂ p) (fun p => p.2.2 * im₂ p) ++
          pair (5 / 4) (by norm_num) re₃ im₃)
  | 4 =>
      ⟨1 / 8, by norm_num, fun p => 35 * p.2.2 ^ 4 - 30 * sqRadius p * p.2.2 ^ 2 + 3 * sqRadius p ^ 2⟩ ::
        (pair 5 (by norm_num)
          (fun p => p.1 * (7 * p.2.2 ^ 3 - 3 * sqRadius p * p.2.2))
          (fun p => p.2.1 * (7 * p.2.2 ^ 3 - 3 * sqRadius p * p.2.2)) ++
          pair (5 / 2) (by norm_num)
            (fun p => (7 * p.2.2 ^ 2 - sqRadius p) * re₂ p)
            (fun p => (7 * p.2.2 ^ 2 - sqRadius p) * im₂ p) ++
          pair 35 (by norm_num) (fun p => p.2.2 * re₃ p) (fun p => p.2.2 * im₃ p) ++
          pair (35 / 8) (by norm_num) re₄ im₄)
  | _ => []

private noncomputable def featureTerm (f : Feature) (p q : Triple) : ℝ :=
  f.weight * f.eval p * f.eval q

private noncomputable def featureKernel (fs : List Feature) (p q : Triple) : ℝ :=
  (fs.map (fun f => featureTerm f p q)).sum

private theorem featureTerm_nonneg {I : Type*} [Fintype I] (p : I → Triple) (b : I → ℝ)
    (f : Feature) : 0 ≤ ∑ j, ∑ l, b j * b l * featureTerm f (p j) (p l) := by
  have h : (∑ j, ∑ l, b j * b l * featureTerm f (p j) (p l)) =
      f.weight * (∑ j, b j * f.eval (p j)) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold featureTerm
    ring
  rw [h]
  exact mul_nonneg f.nonneg (sq_nonneg _)

private theorem featureKernel_nonneg {I : Type*} [Fintype I] (p : I → Triple) (b : I → ℝ)
    (fs : List Feature) : 0 ≤ ∑ j, ∑ l, b j * b l * featureKernel fs (p j) (p l) := by
  induction fs with
  | nil => simp [featureKernel]
  | cons f fs ih =>
    have h (x y : Triple) : featureKernel (f :: fs) x y = featureTerm f x y + featureKernel fs x y := rfl
    simp_rw [h, mul_add, Finset.sum_add_distrib]
    exact add_nonneg (featureTerm_nonneg p b f) ih

private theorem featureKernel_eq (k : ℕ) (hk : k ≤ 4) (p q : Triple) :
    featureKernel (features k) p q = legPolynomial k (dot p q) (dot p p * dot q q) := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
    simp [featureKernel, featureTerm, features, pair, legPolynomial, dot, sqRadius,
      re₂, im₂, re₃, im₃, re₄, im₄] <;> ring

/-- The Gram inequality holds for arbitrary, possibly zero or nonunit, vectors in
three coordinates. This is necessary for the projections of the four-dimensional points. -/
theorem legPolynomial_nonneg {I : Type*} [Fintype I] (k : ℕ) (hk : k ≤ 4)
    (p : I → Triple) (b : I → ℝ) :
    0 ≤ ∑ j, ∑ l, b j * b l * legPolynomial k (dot (p j) (p l)) (dot (p j) (p j) * dot (p l) (p l)) := by
  simpa only [featureKernel_eq k hk] using featureKernel_nonneg p b (features k)

end Journal.Zonal3
