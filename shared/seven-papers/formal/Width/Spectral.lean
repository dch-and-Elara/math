import Width.LocalReturn
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Complex.Basic

open scoped Matrix Matrix.Norms.Operator BigOperators ENNReal

namespace Width

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The spectral radius of a real matrix uses its complex spectrum. -/
noncomputable def realSpectralRadius (P : Matrix I I ℝ) : ℝ :=
  (spectralRadius ℂ (P.map Complex.ofRealHom)).toReal

/-- A monotone cone bound controls the moduli of all complex eigenvalues. -/
theorem spectralRadius_le_of_cone_bound (G : ConeGauge I) (P : Matrix I I ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {c : ℝ} (hc : 0 ≤ c)
    (hcontract : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → G.V (P *ᵥ x) ≤ c * G.V x) :
    spectralRadius ℂ (P.map Complex.ofRealHom) ≤ ENNReal.ofReal c := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le (fun z hz => ?_)
  let B := P.map Complex.ofRealHom
  have hce : Module.End.HasEigenvalue B.mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  obtain ⟨u,hu⟩ := hce.exists_hasEigenvector
  let x : I → ℝ := fun i => ‖u i‖
  have hx : x ≠ 0 := by
    intro h
    apply hu.2
    funext i
    exact norm_eq_zero.mp (congrFun h i)
  have hxi (i : I) : 0 ≤ x i := norm_nonneg _
  have horder : ∀ i, (‖z‖ • x) i ≤ (P *ᵥ x) i := by
    intro i
    calc
      _ = ‖(z • u) i‖ := by simp [x,Pi.smul_apply,smul_eq_mul]
      _ = ‖(B *ᵥ u) i‖ := by rw [← hu.apply_eq_smul]; rfl
      _ ≤ _ := by
        simp only [Matrix.mulVec,dotProduct]
        refine (norm_sum_le _ _).trans_eq ?_
        apply Finset.sum_congr rfl
        intro j _
        simp [B,x,Real.norm_eq_abs,abs_of_nonneg (hP i j)]
  have hh := (G.mono (‖z‖ • x) _ (fun i => mul_nonneg (norm_nonneg _) (hxi i)) horder).trans
    (hcontract x hxi)
  rw [G.hom _ _ (norm_nonneg _) hxi] at hh
  have hzc := (mul_le_mul_iff_of_pos_right (G.pos x hxi hx)).mp hh
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hzc

theorem realSpectralRadius_eq_of_eigen_cone_bound (G : ConeGauge I) (P : Matrix I I ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {c : ℝ} (hc : 0 ≤ c)
    (hcontract : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → G.V (P *ᵥ x) ≤ c * G.V x)
    (v : I → ℝ) (hv : v ≠ 0) (he : P *ᵥ v = c • v) :
    realSpectralRadius P = c := by
  let B := P.map Complex.ofRealHom
  let u : I → ℂ := fun i => v i
  have hu : u ≠ 0 := by
    intro h
    apply hv
    funext i
    exact Complex.ofReal_eq_zero.mp (congrFun h i)
  have he' : B *ᵥ u = (c : ℂ) • u := by
    funext i
    have h := congrArg (fun w : I → ℝ => (w i : ℂ)) he
    simpa [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,B,u] using h
  have hce : Module.End.HasEigenvalue B.mulVecLin (c : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he',hu⟩)
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin] at hce
  have hs := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hce
  have hlow : ENNReal.ofReal c ≤ spectralRadius ℂ B := by
    rw [spectralRadius_eq_of_unital]
    have h := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ B) => ‖z‖ₑ) (c : ℂ) hs
    simpa [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using h
  have heq := le_antisymm (spectralRadius_le_of_cone_bound G P hP hc hcontract) hlow
  exact (congrArg ENNReal.toReal heq).trans (ENNReal.toReal_ofReal hc)

#print axioms realSpectralRadius_eq_of_eigen_cone_bound

end Width

