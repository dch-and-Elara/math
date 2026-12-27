import Affine.Noise
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset Matrix

namespace Affine

noncomputable def majority3 (x : Cube (Fin 3)) : ℝ :=
  (sign (x 0) + sign (x 1) + sign (x 2) - sign (x 0) * sign (x 1) * sign (x 2)) / 2

def majorityMatrix : Matrix (Fin 3) (Fin 3) Bit := !![1, 1, 0; 1, 0, 1; 0, 1, 0]

theorem majorityMatrix_det : majorityMatrix.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  decide

theorem majority3_range (x : Cube (Fin 3)) : majority3 x = -1 ∨ majority3 x = 1 := by
  rcases bit_cases (x 0) with h0 | h0 <;> rcases bit_cases (x 1) with h1 | h1 <;>
    rcases bit_cases (x 2) with h2 | h2 <;> norm_num [majority3, h0, h1, h2]

theorem majority3_increasing : IsIncreasing majority3 := by
  intro x i hi
  fin_cases i
  all_goals first | change x 0 = 0 at hi | change x 1 = 0 at hi | change x 2 = 0 at hi
  all_goals
    rcases bit_cases (x 0) with h0 | h0 <;> rcases bit_cases (x 1) with h1 | h1 <;>
    rcases bit_cases (x 2) with h2 | h2 <;>
    simp_all only
  all_goals norm_num [majority3, Pi.add_apply, axis, Pi.single_apply, h0, h1, h2]

theorem sign_bit_add (a b : Bit) : sign (a + b) = - (sign a * sign b) := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    first | (rw [show (1 : Bit) + 1 = 0 by decide]; norm_num) | norm_num

private theorem walsh_pair3 (x : Cube (Fin 3)) (i j : Fin 3) (h : i ≠ j) :
    walsh {i,j} x = sign (x i) * sign (x j) := by
  simp [walsh, h]

private theorem walsh_full3 (x : Cube (Fin 3)) :
    walsh {0,1,2} x = sign (x 0) * sign (x 1) * sign (x 2) := by
  have h0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [walsh, prod_insert h0, prod_insert h1, prod_singleton]
  ring

private theorem majority_rows (x : Cube (Fin 3)) :
    (affine majorityMatrix 0 x) 0 = x 0 + x 1 ∧
    (affine majorityMatrix 0 x) 1 = x 0 + x 2 ∧
    (affine majorityMatrix 0 x) 2 = x 1 := by
  simp [affine, majorityMatrix, dotProduct, Fin.sum_univ_three]

private noncomputable def fourTerms (a b c d : Finset (Fin 3)) (sa sb sc sd : ℝ) :
    Cube (Fin 3) → ℝ :=
  sa • walsh a + sb • walsh b + sc • walsh c + sd • walsh d

private theorem majority_formula :
    majority3 = fourTerms {0} {1} {2} {0,1,2} (1/2) (1/2) (1/2) (-1/2) := by
  funext x
  simp [fourTerms, majority3, walsh_full3]
  ring

private theorem transformed_formula :
    majority3 ∘ affine majorityMatrix 0 =
      fourTerms {0,1} {0,2} {1} {2} (-1/2) (-1/2) (1/2) (-1/2) := by
  funext x
  obtain ⟨h0,h1,h2⟩ := majority_rows x
  change majority3 (affine majorityMatrix 0 x) = _
  rw [majority3, h0, h1, h2, sign_bit_add, sign_bit_add]
  have e01 : (0 : Fin 3) ≠ 1 := by decide
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  simp only [fourTerms, Pi.add_apply, Pi.smul_apply, smul_eq_mul, walsh_pair3 _ _ _ e01,
    walsh_pair3 _ _ _ e02, walsh_singleton]
  have sq (i : Fin 3) : sign (x i) ^ 2 = 1 := by
    rcases bit_cases (x i) with h | h <;> norm_num [h]
  have hmul : -(sign (x 0) * sign (x 1)) * -(sign (x 0) * sign (x 2)) * sign (x 1) =
      sign (x 2) := by
    calc
      _ = sign (x 0) ^ 2 * sign (x 1) ^ 2 * sign (x 2) := by ring
      _ = _ := by rw [sq, sq, one_mul, one_mul]
  rw [hmul]
  ring

private theorem fourTerms_coeff (a b c d : Finset (Fin 3)) (sa sb sc sd : ℝ) (S : Finset (Fin 3)) :
    walshCoeff (fourTerms a b c d sa sb sc sd) S =
      (if S = a then sa else 0) + (if S = b then sb else 0) +
      (if S = c then sc else 0) + (if S = d then sd else 0) := by
  change coeffLinear S (fourTerms a b c d sa sb sc sd) = _
  simp only [fourTerms, map_add, map_smul, smul_eq_mul]
  change sa * walshCoeff (walsh a) S + sb * walshCoeff (walsh b) S +
    sc * walshCoeff (walsh c) S + sd * walshCoeff (walsh d) S = _
  simp_rw [walsh_orthogonal, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

private theorem fourTerms_moment (α : ℝ)
    (a b c d : Finset (Fin 3)) (sa sb sc sd : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    moment α (fourTerms a b c d sa sb sc sd) =
      (a.card : ℝ)^α * sa^2 + (b.card : ℝ)^α * sb^2 +
      (c.card : ℝ)^α * sc^2 + (d.card : ℝ)^α * sd^2 := by
  unfold moment
  have h (S : Finset (Fin 3)) :
      (S.card : ℝ)^α * walshCoeff (fourTerms a b c d sa sb sc sd) S ^ 2 =
        (if S = a then (a.card : ℝ)^α * sa^2 else 0) +
        (if S = b then (b.card : ℝ)^α * sb^2 else 0) +
        (if S = c then (c.card : ℝ)^α * sc^2 else 0) +
        (if S = d then (d.card : ℝ)^α * sd^2 else 0) := by
    rw [fourTerms_coeff]
    by_cases h₁ : S = a
    · simp [h₁, hab, hac, had]
    by_cases h₂ : S = b
    · simp [h₂, Ne.symm hab, hbc, hbd]
    by_cases h₃ : S = c
    · simp [h₃, Ne.symm hac, Ne.symm hbc, hcd]
    by_cases h₄ : S = d
    · simp [h₄, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    simp [h₁, h₂, h₃, h₄]
  simp_rw [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem majority_moment_difference (α : ℝ) :
    moment α majority3 - moment α (majority3 ∘ affine majorityMatrix 0) =
      (1 + (3 : ℝ)^α - 2 * (2 : ℝ)^α) / 4 := by
  rw [transformed_formula, majority_formula]
  rw [fourTerms_moment, fourTerms_moment] <;> try decide
  have h3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have hp : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hq : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  simp [h3, hp, hq]
  ring

theorem three_bit_high_moment_counterexample {α : ℝ} (hα : 1 < α) :
    IsIncreasing majority3 ∧ majorityMatrix.det ≠ 0 ∧
      (∀ x, majority3 x = -1 ∨ majority3 x = 1) ∧
      moment α (majority3 ∘ affine majorityMatrix 0) < moment α majority3 := by
  refine ⟨majority3_increasing, majorityMatrix_det, majority3_range, ?_⟩
  have hsc := (strictConvexOn_rpow hα).2
  have hc := hsc (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (3 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num)
    (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hc
  rw [show (1/2 : ℝ) * 1 + (1/2 : ℝ) * 3 = 2 by norm_num] at hc
  have h := majority_moment_difference (α := α)
  linarith

#print axioms three_bit_high_moment_counterexample

end Affine




