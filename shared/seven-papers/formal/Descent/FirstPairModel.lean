import Descent.FirstPairField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Seven.Descent.FirstPair

open IntermediateField NumberField Seven.Mumford Polynomial

noncomputable section

theorem field_degree : Module.finrank ℚ K = 4 := by
  rw [← Module.finrank_mul_finrank ℚ S K, QuadraticAlgebra.finrank_eq_two,
    QuadraticAlgebra.finrank_eq_two]

/-- In this concrete number field z generates both quadratic layers. -/
theorem root_generates : IntermediateField.adjoin ℚ ({root} : Set K) = ⊤ := by
  let A := IntermediateField.adjoin ℚ ({root} : Set K)
  have hz : root ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hs : radical ∈ A := by
    have he : radical = (root^2 - root + 3) / 2 := by
      rw [root_sq]
      ring
    rw [he]
    exact A.div_mem (add_mem (sub_mem (pow_mem hz 2) hz) (ofNat_mem _ 3)) (ofNat_mem _ 2)
  have hq (q : ℚ) : algebraMap S K (algebraMap ℚ S q) ∈ A := by
    rw [← IsScalarTower.algebraMap_apply]
    exact A.algebraMap_mem _
  have hS (u : S) : algebraMap S K u ∈ A := by
    have hu := QuadraticAlgebra.re_smul_add_im_smul u
    rw [Algebra.smul_def,Algebra.smul_def,mul_one] at hu
    rw [← hu,map_add,map_mul]
    exact add_mem (hq _) (mul_mem (hq _) hs)
  apply top_unique
  intro u _
  have hu := QuadraticAlgebra.re_smul_add_im_smul u
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at hu
  rw [← hu]
  exact add_mem (hS _) (mul_mem (hS _) hz)

theorem minpoly_root : minpoly ℚ root = polynomial F := by
  have hf : polynomial F = X^4 + (-2*X^3+7*X^2-6*X-3) := by
    norm_num [polynomial,F,QPoly.eval,map_ofNat]
    ring
  have hm : (polynomial F).Monic := by rw [hf]; exact monic_X_pow_add (by compute_degree!)
  have hv : aeval root (polynomial F) = 0 := (aeval_polynomial root F).trans root_F
  have hi := IsIntegral.of_finite ℚ root
  have hd := IntermediateField.adjoin.finrank hi
  rw [root_generates,IntermediateField.finrank_top',field_degree] at hd
  symm
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd ℚ root hv) (by rw [hf,← hd]; compute_degree!)

theorem irreducible_F : Irreducible (polynomial F) := by
  rw [← minpoly_root]
  exact minpoly.irreducible (IsIntegral.of_finite ℚ root)

end
end Seven.Descent.FirstPair
