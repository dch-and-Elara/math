import Shorting.Operators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Journal.Shorting

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem quad_sum {J : Type*} (s : Finset J) (A : J → Mat n) (x : Space n) :
    quad (∑ j ∈ s, A j) x = ∑ j ∈ s, quad (A j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

/-- The two-term weighted square inequality, for any normed space. -/
theorem norm_add_sq_le {U : Type*} [SeminormedAddCommGroup U]
    {γ : ℝ} (hγ : 0 < γ) (x y : U) :
    ‖x + y‖ ^ 2 ≤ (1 + γ) * ‖x‖ ^ 2 + (1 + γ⁻¹) * ‖y‖ ^ 2 := by
  have h := mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg (γ * ‖x‖ - ‖y‖))
  have hid : γ⁻¹ * (γ * ‖x‖ - ‖y‖) ^ 2 =
      (1 + γ) * ‖x‖ ^ 2 + (1 + γ⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2 := by
    field_simp [hγ.ne']
    ring
  rw [hid] at h
  exact ((sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
    (norm_add_le _ _)).trans (sub_nonneg.mp h)

private theorem quad_le_weighted_split {B : Mat n} (hB : B.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) (x y : Space n) :
    quad B x ≤ (1 + γ) * (quad B y + γ⁻¹ * quad B (x - y)) := by
  let R := (factor B hB).toEuclideanLin
  have h := norm_add_sq_le hγ (R y) (R (x - y))
  have hsum : R y + R (x - y) = R x := by rw [← map_add]; simp [add_comm y]
  rw [hsum] at h
  simp only [quad_factor hB]
  change ‖R x‖ ^ 2 ≤ (1 + γ) * (‖R y‖ ^ 2 + γ⁻¹ * ‖R (x - y)‖ ^ 2)
  refine h.trans_eq ?_
  field_simp [hγ.ne']
  ring

/-- A row dominated by both matrices is dominated by the scaled parallel sum.
No invertibility is required of the row or of either operand. -/
theorem le_smul_parallelSum {B D C : Mat n} (hB : B.PosSemidef) (hD : D.PosSemidef)
    (hC : C.PosSemidef) {γ : ℝ} (hγ : 0 < γ) (hBD : B ≼ D) (hBC : B ≼ C) :
    B ≼ (1 + γ) • parallelSum D (γ⁻¹ • C) hD (hC.smul (inv_nonneg.mpr hγ.le)) := by
  let hscale : (γ⁻¹ • C).PosSemidef := hC.smul (inv_nonneg.mpr hγ.le)
  let T := parallelSum D (γ⁻¹ • C) hD hscale
  have hcoef : 0 ≤ 1 + γ := add_nonneg zero_le_one hγ.le
  apply loewner_of_quad_le hB.isHermitian
    ((parallelSum_posSemidef D (γ⁻¹ • C) hD hscale).smul hcoef).isHermitian
  intro x
  obtain ⟨y, hy⟩ := (parallelSum_isLeast D (γ⁻¹ • C) hD hscale x).1
  change quad D y + quad (γ⁻¹ • C) (x - y) = quad T x at hy
  change quad B x ≤ quad ((1 + γ) • T) x
  rw [quad_smul, ← hy, quad_smul]
  exact (quad_le_weighted_split hB hγ x y).trans (mul_le_mul_of_nonneg_left
    (add_le_add (quad_le hBD y)
      (mul_le_mul_of_nonneg_left (quad_le hBC (x - y)) (inv_nonneg.mpr hγ.le))) hcoef)

section Rows

variable {J : Type*} [Fintype J]

/-- The weighted bin average in §7.2. -/
noncomputable def weightedRows (p : J → ℝ) (B : J → Mat n) : Mat n :=
  ∑ j, p j • B j

omit [Fintype n] [DecidableEq n] in
theorem weightedRows_posSemidef (p : J → ℝ) (B : J → Mat n)
    (hp : ∀ j, 0 ≤ p j) (hB : ∀ j, (B j).PosSemidef) :
    (weightedRows p B).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun j _ => (hB j).smul (hp j))

private theorem row_le_sum (B : J → Mat n) (hB : ∀ j, (B j).PosSemidef) (j : J) :
    B j ≼ ∑ k, B k := by
  apply loewner_of_quad_le (hB j).isHermitian
    (Matrix.posSemidef_sum Finset.univ (fun k _ => hB k)).isHermitian
  intro x
  rw [quad_sum]
  exact Finset.single_le_sum (fun k _ => quad_nonneg (hB k) x) (Finset.mem_univ j)

private theorem scaled_sum_le_weightedRows (p : J → ℝ) (B : J → Mat n)
    (hB : ∀ j, (B j).PosSemidef) {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hp : ∀ j, p₀ ≤ p j) :
    γ⁻¹ • (∑ j, B j) ≼ (γ * p₀)⁻¹ • weightedRows p B := by
  have hC : (∑ j, B j).PosSemidef := Matrix.posSemidef_sum Finset.univ (fun j _ => hB j)
  have hA := weightedRows_posSemidef p B (fun j => hp₀.le.trans (hp j)) hB
  apply loewner_of_quad_le (hC.smul (inv_nonneg.mpr hγ.le)).isHermitian
    (hA.smul (inv_nonneg.mpr (mul_nonneg hγ.le hp₀.le))).isHermitian
  intro x
  simp only [quad_smul, quad_sum, weightedRows]
  have hid : (γ * p₀)⁻¹ * p₀ = γ⁻¹ := by field_simp [hγ.ne', hp₀.ne']
  calc
    γ⁻¹ * (∑ j, quad (B j) x) = (γ * p₀)⁻¹ * ∑ j, p₀ * quad (B j) x := by
      rw [← Finset.mul_sum, ← mul_assoc, hid]
    _ ≤ (γ * p₀)⁻¹ * ∑ j, p j * quad (B j) x := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg hγ.le hp₀.le))
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hp j) (quad_nonneg (hB j) x))

/-- The three inequalities labelled `caps` in §7.2, with `p₀ = P t^k`.
The witness uses both shorts in the paper and the variational parallel sum.
It is supported on the range of the unweighted bin sum and on the cell subspace. -/
theorem caps_of_dominated_rows (A : Mat n) (hA : A.PosSemidef) (S : Submodule ℂ (Space n))
    (B : J → Mat n) (p : J → ℝ) {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hp : ∀ j, p₀ ≤ p j) (hB : ∀ j, (B j).PosSemidef)
    (hdom : ∀ j, B j ≼ A) (hsupport : ∀ j, SupportedOn (B j) S) :
    ∃ τ : Mat n, τ.PosSemidef ∧ SupportedOn τ S ∧
      SupportedOn τ (LinearMap.range ((∑ j, B j) : Mat n).toEuclideanLin) ∧
      τ ≼ shorted A hA S ∧ τ ≼ (γ * p₀)⁻¹ • weightedRows p B ∧
      ∀ j, B j ≼ (1 + γ) • τ := by
  let R := shorted A hA S
  have hR : R.PosSemidef := shorted_posSemidef A hA S
  let C : Mat n := ∑ j, B j
  have hC : C.PosSemidef := Matrix.posSemidef_sum Finset.univ (fun j _ => hB j)
  let U := LinearMap.range C.toEuclideanLin
  let D := shorted R hR U
  have hD : D.PosSemidef := shorted_posSemidef R hR U
  let hscale : (γ⁻¹ • C).PosSemidef := hC.smul (inv_nonneg.mpr hγ.le)
  let τ := parallelSum D (γ⁻¹ • C) hD hscale
  have hτ : τ.PosSemidef := parallelSum_posSemidef D (γ⁻¹ • C) hD hscale
  have hτD : τ ≼ D := parallelSum_le_left D (γ⁻¹ • C) hD hscale
  have hτR : τ ≼ R := loewner_trans hτD (shorted_le R hR U)
  refine ⟨τ, hτ, supportedOn_of_loewner hτ hR.isHermitian hτR (shorted_supported A hA S),
    supportedOn_of_loewner hτ hD.isHermitian hτD (shorted_supported R hR U), hτR, ?_, ?_⟩
  · exact loewner_trans (parallelSum_le_right D (γ⁻¹ • C) hD hscale)
      (scaled_sum_le_weightedRows p B hB hγ hp₀ hp)
  · intro j
    have hjC : B j ≼ C := row_le_sum B hB j
    have hjR : B j ≼ R := le_shorted (hB j) hA (hsupport j) (hdom j)
    have hjU : SupportedOn (B j) U :=
      supportedOn_of_loewner (hB j) hC.isHermitian hjC le_rfl
    have hjD : B j ≼ D := le_shorted (hB j) hR hjU hjR
    exact le_smul_parallelSum (hB j) hD hC hγ hjD hjC

end Rows

#print axioms le_smul_parallelSum
#print axioms caps_of_dominated_rows

end Journal.Shorting
