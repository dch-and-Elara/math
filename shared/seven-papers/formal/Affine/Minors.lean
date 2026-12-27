import Affine.Cube
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Determinant

open scoped BigOperators
open Finset Matrix Module Set

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinant_support_matching {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (hA : A.det ≠ 0) :
    ∃ e : Equiv.Perm ι, ∀ i, A i (e i) ≠ 0 := by
  classical
  by_contra! h
  apply hA
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨j, hj⟩ := h e.symm
  have hp : (∏ i, A (e i) i) = 0 := by
    apply Finset.prod_eq_zero (mem_univ (e.symm j))
    simpa using hj
  simp [hp]

variable [LinearOrder ι]

abbrev Reveal (ι : Type*) (k : ℕ) := Set.powersetCard ι k

noncomputable def slot {k : ℕ} (S : Reveal ι k) : Fin k ↪o ι :=
  Set.powersetCard.ofFinEmbEquiv.symm S

noncomputable def minor {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix ι ι R) (S J : Reveal ι k) : Matrix (Fin k) (Fin k) R :=
  A.submatrix (slot S) (slot J)

noncomputable def compound {R : Type*} [CommRing R] (A : Matrix ι ι R) (k : ℕ) :
    Matrix (Reveal ι k) (Reveal ι k) R :=
  fun S J => (minor A S J).det

theorem compound_toMatrix {R : Type*} [CommRing R] (A : Matrix ι ι R) (k : ℕ) :
    compound A k = LinearMap.toMatrix ((Pi.basisFun R ι).exteriorPower k)
      ((Pi.basisFun R ι).exteriorPower k) (exteriorPower.map k A.mulVecLin) := by
  apply Matrix.ext
  intro S J
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  let C := Matrix.of (fun (i j : Fin k) => A (slot S j) (slot J i))
  have hC : C = (minor A S J)ᵀ := rfl
  have hentry (i j : Fin k) :
      (Pi.basisFun R ι).coord (Set.powersetCard.ofFinEmbEquiv.symm S j)
        ((A.mulVecLin ∘ Pi.basisFun R ι ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm J)) i)
        = C i j := by
    simp [C, slot, Pi.basisFun_apply]
  change (minor A S J).det = (Matrix.of _).det
  calc
    (minor A S J).det = C.det := by rw [hC, det_transpose]
    _ = _ := congrArg Matrix.det (Matrix.ext fun i j => (hentry i j).symm)

theorem compound_mul {R : Type*} [CommRing R] (A B : Matrix ι ι R) (k : ℕ) :
    compound (A * B) k = compound A k * compound B k := by
  simp only [compound_toMatrix, Matrix.mulVecLin_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

@[simp] theorem compound_one {R : Type*} [CommRing R] (k : ℕ) :
    compound (1 : Matrix ι ι R) k = 1 := by
  rw [compound_toMatrix, Matrix.mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- A single permutation simultaneously matches all size-k row sets to invertible minors. -/
theorem reveal_matching {K : Type*} [Field K] (A : Matrix ι ι K) (hA : A.det ≠ 0)
    (k : ℕ) : ∃ e : Equiv.Perm (Reveal ι k), ∀ S, (minor A S (e S)).det ≠ 0 := by
  classical
  have he : compound A k * compound A⁻¹ k = 1 := by
    rw [← compound_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), compound_one]
  have hd : (compound A k).det * (compound A⁻¹ k).det = 1 := by
    rw [← det_mul, he, det_one]
  apply determinant_support_matching (compound A k)
  intro h
  rw [h, zero_mul] at hd
  exact zero_ne_one hd

#print axioms reveal_matching

end Affine


