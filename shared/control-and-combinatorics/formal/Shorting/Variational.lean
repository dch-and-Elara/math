import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

namespace Journal.Shorting

open Matrix
open scoped ComplexOrder InnerProductSpace

abbrev Mat (n : Type*) := Matrix n n ℂ
abbrev Space (n : Type*) := EuclideanSpace ℂ n

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Löwner domination of complex matrices. -/
def Loewner (A B : Mat n) : Prop := (B - A).PosSemidef

scoped infix:50 " ≼ " => Loewner

omit [Fintype n] [DecidableEq n] in
theorem loewner_refl (A : Mat n) : A ≼ A := by
  simp [Loewner, Matrix.PosSemidef.zero]

omit [Fintype n] [DecidableEq n] in
theorem loewner_trans {A B C : Mat n} (h₁ : A ≼ B) (h₂ : B ≼ C) : A ≼ C := by
  change (B - A).PosSemidef at h₁
  change (C - B).PosSemidef at h₂
  change (C - A).PosSemidef
  simpa only [sub_add_sub_cancel] using h₂.add h₁

/-- The real quadratic form of a matrix on Euclidean coordinates. -/
noncomputable def quad (A : Mat n) (x : Space n) : ℝ :=
  (⟪x, A.toEuclideanLin x⟫_ℂ).re

theorem quad_eq_dot (A : Mat n) (x : Space n) :
    quad A x = (star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)).re := by
  rw [quad, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin]
  exact congrArg Complex.re (dotProduct_comm _ _)

@[simp] theorem quad_zero (x : Space n) : quad 0 x = 0 := by
  simp [quad]

@[simp] theorem quad_add (A B : Mat n) (x : Space n) :
    quad (A + B) x = quad A x + quad B x := by
  simp [quad, inner_add_right]

@[simp] theorem quad_sub (A B : Mat n) (x : Space n) :
    quad (A - B) x = quad A x - quad B x := by
  simp [quad, inner_sub_right]

@[simp] theorem quad_smul (t : ℝ) (A : Mat n) (x : Space n) :
    quad (t • A) x = t * quad A x := by
  change quad ((t : ℂ) • A) x = _
  rw [quad_eq_dot, quad_eq_dot, Matrix.smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul, Complex.mul_re]

@[simp] theorem quad_smul_vector (t : ℝ) (A : Mat n) (x : Space n) :
    quad A (t • x) = t ^ 2 * quad A x := by
  rw [quad_eq_dot, quad_eq_dot]
  change (star ((t : ℂ) • WithLp.ofLp x) ⬝ᵥ
    (A *ᵥ ((t : ℂ) • WithLp.ofLp x))).re = _
  rw [Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct]
  simp [smul_eq_mul, Complex.mul_re, pow_two, mul_assoc]

theorem quad_nonneg {A : Mat n} (hA : A.PosSemidef) (x : Space n) : 0 ≤ quad A x := by
  rw [quad_eq_dot]
  exact hA.re_dotProduct_nonneg _

theorem posSemidef_of_quad_nonneg {A : Mat n} (hA : A.IsHermitian)
    (h : ∀ x, 0 ≤ quad A x) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro x
  apply Complex.nonneg_iff.mpr
  exact ⟨by simpa only [quad_eq_dot, WithLp.ofLp_toLp] using h (WithLp.toLp 2 x),
    (hA.im_star_dotProduct_mulVec_self x).symm⟩

theorem quad_le {A B : Mat n} (h : A ≼ B) (x : Space n) : quad A x ≤ quad B x := by
  have hq := quad_nonneg h x
  rwa [quad_sub, sub_nonneg] at hq

theorem loewner_of_quad_le {A B : Mat n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x, quad A x ≤ quad B x) : A ≼ B :=
  posSemidef_of_quad_nonneg (hB.sub hA) (fun x => by
    rw [quad_sub, sub_nonneg]
    exact h x)

theorem quad_congruence [Fintype m] [DecidableEq m]
    (A : Mat m) (P : Matrix m n ℂ) (x : Space n) :
    quad (Pᴴ * A * P) x = quad A (P.toEuclideanLin x) := by
  simp only [quad_eq_dot, Matrix.ofLp_toLpLin, star_mulVec, dotProduct_mulVec, vecMul_vecMul]

theorem quad_gram [Fintype m] (R : Matrix m n ℂ) (x : Space n) :
    quad (Rᴴ * R) x = ‖R.toEuclideanLin x‖ ^ 2 := by
  rw [quad_eq_dot, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (R.toEuclideanLin x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct_comm] at h
  exact h

/-- A positive matrix has a Gram factor, also at eigenvalue zero. -/
theorem exists_factor {A : Mat n} (hA : A.PosSemidef) : ∃ R : Mat n, Rᴴ * R = A := by
  let U : Mat n := hA.isHermitian.eigenvectorUnitary
  let d (i : n) : ℂ := Real.sqrt (hA.isHermitian.eigenvalues i)
  let D := Matrix.diagonal d
  have hD : Dᴴ = D := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [D, d]
    · simp [D, h, Ne.symm h]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
      ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) =
        (hA.isHermitian.eigenvalues i : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hD,
    mul_assoc U D (D * Uᴴ), ← mul_assoc D D Uᴴ, hDD]
  have h := hA.isHermitian.spectral_theorem
  rw [_root_.Unitary.conjStarAlgAut_apply] at h
  simpa only [U, mul_assoc, Matrix.star_eq_conjTranspose] using h.symm

/-- A chosen Gram factor is sufficient for the projection construction. -/
noncomputable def factor (A : Mat n) (hA : A.PosSemidef) : Mat n :=
  (exists_factor hA).choose

theorem factor_spec {A : Mat n} (hA : A.PosSemidef) :
    (factor A hA)ᴴ * factor A hA = A := (exists_factor hA).choose_spec

theorem quad_factor {A : Mat n} (hA : A.PosSemidef) (x : Space n) :
    quad A x = ‖(factor A hA).toEuclideanLin x‖ ^ 2 := by
  rw [← quad_gram, factor_spec]

section Projection

variable {V U : Type*} [AddCommGroup V] [Module ℂ V]
variable [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

/-- The matrix of the Gram form of a linear map into a finite-dimensional Hilbert space. -/
noncomputable def gram (F : Space n →ₗ[ℂ] U) : Mat n :=
  Matrix.toEuclideanLin.symm (F.adjoint ∘ₗ F)

theorem gram_toEuclideanLin (F : Space n →ₗ[ℂ] U) :
    (gram F).toEuclideanLin = F.adjoint ∘ₗ F := LinearEquiv.apply_symm_apply _ _

theorem quad_gram_map (F : Space n →ₗ[ℂ] U) (x : Space n) :
    quad (gram F) x = ‖F x‖ ^ 2 := by
  rw [quad, gram_toEuclideanLin, LinearMap.comp_apply, F.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem gram_isHermitian (F : Space n →ₗ[ℂ] U) : (gram F).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rw [gram_toEuclideanLin]
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

theorem gram_posSemidef (F : Space n →ₗ[ℂ] U) : (gram F).PosSemidef :=
  posSemidef_of_quad_nonneg (gram_isHermitian F) (fun x => by
    rw [quad_gram_map]
    exact sq_nonneg _)

/-- Project away the subspace of allowed corrections to the image. -/
noncomputable def residual (F : Space n →ₗ[ℂ] U) (Z : V →ₗ[ℂ] U) :
    Space n →ₗ[ℂ] U :=
  (LinearMap.range Z)ᗮ.starProjection.toLinearMap ∘ₗ F

omit [Fintype n] [DecidableEq n] in
/-- Orthogonal projection gives an attained minimum, regardless of the rank of the
correction map. -/
theorem residual_isLeast (F : Space n →ₗ[ℂ] U) (Z : V →ₗ[ℂ] U) (x : Space n) :
    IsLeast (Set.range fun z : V => ‖F x + Z z‖ ^ 2) (‖residual F Z x‖ ^ 2) := by
  let T := LinearMap.range Z
  have hproj : T.starProjection (F x) ∈ T := T.starProjection_apply_mem _
  obtain ⟨z, hz⟩ := hproj
  constructor
  · refine ⟨-z, ?_⟩
    change ‖F x + Z (-z)‖ ^ 2 = ‖Tᗮ.starProjection (F x)‖ ^ 2
    rw [map_neg, hz, ← sub_eq_add_neg, Submodule.starProjection_orthogonal_val]
  · rintro _ ⟨z', rfl⟩
    have hk : Tᗮ.starProjection (Z z') = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (K := T) ⟨z', rfl⟩
    have hlin : Tᗮ.starProjection (F x + Z z') = residual F Z x := by
      rw [map_add, hk, add_zero]
      rfl
    rw [← hlin]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      (Tᗮ.norm_starProjection_apply_le _)

end Projection

#print axioms factor_spec
#print axioms residual_isLeast

end Journal.Shorting
