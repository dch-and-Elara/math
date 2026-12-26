import Extension.GramMatroid
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Gram factors realize the rank profile of a real or complex matrix pencil. -/

open Finset Matrix Journal.Weights
open scoped Matrix ComplexOrder MatrixOrder Classical

namespace SS3

noncomputable section

variable {ι K G : Type*} [Fintype ι] [RCLike K] [AddCommGroup G] {d : ℕ}

/-- The group-graded sum of a family of square matrices. -/
def pencilMatrix (A : ι → Matrix (Fin d) (Fin d) K) (w : ι → G) :
    Matrix (Fin d) (Fin d) (WeightAlgebra K G) :=
  ∑ i, weightSymbol K (w i) • (A i).map (algebraMap K (WeightAlgebra K G))

/-- The rank of the sum on each subfamily, including the empty subfamily. -/
def pencilRankProfile (A : ι → Matrix (Fin d) (Fin d) K) (S : Set ι) : ℕ :=
  (∑ i with i ∈ S, A i).rank

variable {J : ι → Type*}

/-- Concatenate the factors, keeping their column types and block indices. -/
def pencilColumns (X : (i : ι) → Matrix (Fin d) (J i) K) : Matrix (Fin d) (Σ i, J i) K :=
  Matrix.of fun a j => X j.1 a j.2

variable [∀ i, Fintype (J i)]

/-- Giving all columns of each factor its block label gives precisely the pencil matrix. -/
theorem pencilMatrix_eq_weightedGram [DecidableEq ι] [∀ i, DecidableEq (J i)]
    (X : (i : ι) → Matrix (Fin d) (J i) K) (w : ι → G) :
    pencilMatrix (fun i => X i * (X i)ᴴ) w = weightedGram (pencilColumns X) (w ∘ Sigma.fst) := by
  classical
  apply Matrix.ext
  intro a b
  rw [weightedGram, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp only [pencilMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Fintype.sum_sigma, Matrix.mul_apply,
    Matrix.conjTranspose_apply, pencilColumns, Matrix.of_apply, Function.comp_apply,
    map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

omit [Fintype ι] in
/-- The Gram matrix of the columns in a subfamily is the sum of its block Grams. -/
theorem pencilColumns_subfamily_gram (X : (i : ι) → Matrix (Fin d) (J i) K) (S : Finset ι) :
    let B := pencilColumns (fun i : S => X i.val)
    B * Bᴴ = ∑ i ∈ S, X i * (X i)ᴴ := by
  dsimp only
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sigma, pencilColumns, Matrix.of_apply]
  exact Finset.sum_coe_sort S (fun i => ∑ j, X i a j * star (X i b j))

/-- The rank of the columns in any subfamily equals the matrix rank of the sum of its blocks. -/
theorem rk_pencilColumns_subfamily (X : (i : ι) → Matrix (Fin d) (J i) K) (S : Finset ι) :
    rk (colMat (pencilColumns X).col) (Sigma.fst ⁻¹' (S : Set ι)) =
      (∑ i ∈ S, X i * (X i)ᴴ).rank := by
  let B := pencilColumns (fun i : S => X i.val)
  have hRange : Set.range B.col = (pencilColumns X).col '' (Sigma.fst ⁻¹' (S : Set ι)) := by
    ext v
    constructor
    · rintro ⟨⟨⟨i, hi⟩, j⟩, rfl⟩
      exact ⟨⟨i, j⟩, hi, rfl⟩
    · rintro ⟨⟨i, j⟩, hi, rfl⟩
      exact ⟨⟨⟨i, hi⟩, j⟩, rfl⟩
  rw [colMat_rk, ← hRange, Matrix.finrank_span_range_col,
    ← Matrix.rank_self_mul_conjTranspose B, pencilColumns_subfamily_gram X S]

/-- The column matroid realizes every value of the rank profile of the block Gram family. -/
theorem rk_pencilColumns_profile (X : (i : ι) → Matrix (Fin d) (J i) K) (S : Set ι) :
    rk (colMat (pencilColumns X).col) (Sigma.fst ⁻¹' S) =
      pencilRankProfile (fun i => X i * (X i)ᴴ) S := by
  have hS : ((univ.filter (fun i => i ∈ S) : Finset ι) : Set ι) = S := by
    ext i
    simp
  simpa only [hS, pencilRankProfile] using rk_pencilColumns_subfamily X (univ.filter (· ∈ S))

theorem rank_pencilColumns (X : (i : ι) → Matrix (Fin d) (J i) K) :
    rank (colMat (pencilColumns X).col) = pencilRankProfile (fun i => X i * (X i)ᴴ) Set.univ := by
  simpa only [Set.preimage_univ, rk, Matroid.eRk_univ_eq, rank]
    using rk_pencilColumns_profile X Set.univ

/-- A positive definite total gives full row rank to the concatenated factors. -/
theorem rank_pencilColumns_of_posDef (X : (i : ι) → Matrix (Fin d) (J i) K)
    (h : (∑ i, X i * (X i)ᴴ).PosDef) : rank (colMat (pencilColumns X).col) = d := by
  rw [rank_pencilColumns]
  simpa [pencilRankProfile] using Matrix.rank_of_isUnit _ h.isUnit

/-- The positive semidefinite square root supplies a Gram factor over the same field. -/
theorem pencil_sqrt_mul_conjTranspose {A : Matrix (Fin d) (Fin d) K} (hA : A.PosSemidef) :
    CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  change CFC.sqrt A * star (CFC.sqrt A) = A
  rw [(CFC.sqrt_nonneg A).star_eq, ← sq, CFC.sq_sqrt A hA.nonneg]

end

end SS3
