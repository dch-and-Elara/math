import Width.BlockTheta
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

open scoped Matrix BigOperators
open Matrix

namespace Width

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Pull a root of an integer polynomial through the larger conjugate,
    even when the original root is a positive power of the rate. -/
theorem conjugateAbove_eval_pow {τ : ℝ} {z : ℂ}
    (hc : ∀ p : Polynomial ℤ, p.eval₂ (Int.castRingHom ℝ) τ = 0 →
      p.eval₂ (Int.castRingHom ℂ) z = 0)
    (p : Polynomial ℤ) (m : ℕ)
    (hp : p.eval₂ (Int.castRingHom ℝ) (τ^m) = 0) :
    p.eval₂ (Int.castRingHom ℂ) (z^m) = 0 := by
  have hz := hc (p.comp (Polynomial.X ^ m)) (by simpa only [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow] using hp)
  simpa only [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow] using hz

/-- An integral nonnegative return cannot attain the theta normalization.
    The gauge is used only to bound the modulus of a complex eigenvalue. -/
theorem no_attaining_integer_product {τ : ℝ} (hτ : 0 < τ) (hconj : ConjugateAbove τ)
    (M : Matrix I I ℤ) (hM : ∀ i j, 0 ≤ M i j) (m : ℕ) (hm : 0 < m)
    (V : (I → ℝ) → ℝ)
    (hVpos : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < V x)
    (hVmono : ∀ x y : I → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ y i) → V x ≤ V y)
    (hVhom : ∀ (c : ℝ) (x : I → ℝ), 0 ≤ c → (∀ i, 0 ≤ x i) → V (c • x) = c * V x)
    (hcontract : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → V (M.map (Int.castRingHom ℝ) *ᵥ x) ≤ τ^m * V x)
    (v : I → ℝ) (hv : v ≠ 0) :
    M.map (Int.castRingHom ℝ) *ᵥ v ≠ τ^m • v := by
  intro he
  obtain ⟨z,hz,htransfer⟩ := hconj
  let A := M.map (Int.castRingHom ℝ)
  let B := M.map (Int.castRingHom ℂ)
  have hre : Module.End.HasEigenvalue A.mulVecLin (τ^m) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩)
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
    Polynomial.IsRoot, Matrix.charpoly_map, Polynomial.eval_map] at hre
  have hce : Module.End.HasEigenvalue B.mulVecLin (z^m) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      Polynomial.IsRoot, Matrix.charpoly_map, Polynomial.eval_map]
    exact conjugateAbove_eval_pow htransfer M.charpoly m hre
  obtain ⟨u,hu⟩ := hce.exists_hasEigenvector
  let x : I → ℝ := fun i => ‖u i‖
  have hx : x ≠ 0 := by
    intro hx₀
    apply hu.2
    funext i
    exact norm_eq_zero.mp (congrFun hx₀ i)
  have hxi : ∀ i, 0 ≤ x i := fun i => norm_nonneg _
  have horder : ∀ i, (‖z^m‖ • x) i ≤ (A *ᵥ x) i := by
    intro i
    calc
      _ = ‖(z^m • u) i‖ := by simp [x, Pi.smul_apply, smul_eq_mul]
      _ = ‖(B *ᵥ u) i‖ := by rw [← hu.apply_eq_smul]; rfl
      _ ≤ _ := by
        simp only [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans_eq ?_
        apply Finset.sum_congr rfl
        intro j _
        simp [A, B, x, Complex.norm_intCast, hM i j]
  have h := (hVmono _ _ (fun i => mul_nonneg (norm_nonneg _) (hxi i)) horder).trans (hcontract x hxi)
  change V (‖z^m‖ • x) ≤ τ^m * V x at h
  rw [hVhom _ _ (norm_nonneg _) hxi, norm_pow] at h
  exact (not_lt_of_ge ((mul_le_mul_iff_of_pos_right (hVpos x hxi hx)).mp h))
    (pow_lt_pow_left₀ hz hτ.le hm.ne')

end Width





