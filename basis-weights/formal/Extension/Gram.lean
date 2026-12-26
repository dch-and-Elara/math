import Extension.GramCauchyBinet
import Weights.GroupAlgebra
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Group-graded Gram determinants and the support of their nonnegative coefficients. -/

open Finset Function Matrix Journal.Weights
open scoped Matrix Classical

namespace SS3

noncomputable section

variable {I E K G : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
  [RCLike K] [AddCommGroup G]

/-- The formal matrix `A diag([w e]) Aᴴ` with scalar entries included at weight zero. -/
def weightedGram (A : Matrix I E K) (w : E → G) : Matrix I I (WeightAlgebra K G) :=
  (A.map (algebraMap K (WeightAlgebra K G)) * Matrix.diagonal (fun e => weightSymbol K (w e))) *
    A.conjTranspose.map (algebraMap K (WeightAlgebra K G))

/-- The determinant of the square minor on the designated columns. -/
def minorDet (A : Matrix I E K) (s : MinorIndex I E) : K :=
  (A.submatrix id (minorEmbedding s)).det

/-- The sum of the weights in the subset of columns. -/
def minorWeight (w : E → G) (s : MinorIndex I E) : G := ∑ e ∈ s.val, w e

omit [Fintype E] [DecidableEq I] [DecidableEq E] in
theorem minorWeight_eq_sum_embedding (w : E → G) (s : MinorIndex I E) :
    minorWeight w s = ∑ i, w (minorEmbedding s i) := by
  rw [minorWeight, ← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (minorEquiv s) (fun e => w e.val)).symm

/-- Gram's Cauchy–Binet formula in the group algebra. -/
theorem weightedGram_det (A : Matrix I E K) (w : E → G) :
    (weightedGram A w).det = ∑ s : MinorIndex I E,
      AddMonoidAlgebra.single (minorWeight w s) (RCLike.normSq (minorDet A s) : K) := by
  classical
  rw [weightedGram, det_mul_eq_sum_minors]
  refine Finset.sum_congr rfl fun s _ => ?_
  let ι := algebraMap K (WeightAlgebra K G)
  let b := minorEmbedding s
  let Aₛ := A.submatrix id b
  let d (e : E) := weightSymbol K (w e)
  have hLeft : (A.map ι * Matrix.diagonal d).submatrix id b =
      ι.mapMatrix Aₛ * Matrix.diagonal (fun i => d (b i)) := by
    ext i j
    simp [Matrix.mul_diagonal, Aₛ]
  have hRight : (A.conjTranspose.map ι).submatrix b id = ι.mapMatrix Aₛ.conjTranspose := rfl
  change ((A.map ι * Matrix.diagonal d).submatrix id b).det *
    ((A.conjTranspose.map ι).submatrix b id).det = _
  rw [hLeft, hRight, Matrix.det_mul, Matrix.det_diagonal, ← ι.map_det, ← ι.map_det,
    Matrix.det_conjTranspose]
  change ι Aₛ.det * (∏ i, weightSymbol K (w (b i))) * ι (star Aₛ.det) = _
  rw [prod_weightSymbol, ← minorWeight_eq_sum_embedding w s]
  rw [mul_right_comm, ← map_mul, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
    ← RCLike.normSq_eq_def']
  simp [ι, weightSymbol, minorDet, Aₛ, b, AddMonoidAlgebra.coe_algebraMap]

/-- Each coefficient is the sum of squared norms for the minors of that weight. -/
theorem weightedGram_det_coeff (A : Matrix I E K) (w : E → G) (g : G) :
    (weightedGram A w).det.coeff g =
      ((∑ s : MinorIndex I E with minorWeight w s = g, RCLike.normSq (minorDet A s)) : ℝ) := by
  rw [weightedGram_det, AddMonoidAlgebra.coeff_sum, RCLike.ofReal_sum, Finset.sum_filter]
  change FunLike.evalAddMonoidHom (G →₀ K) g (∑ s : MinorIndex I E, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : minorWeight w s = g <;> simp [AddMonoidAlgebra.coeff_single, h]

/-- Repeated group weights cannot cancel nonzero square minors. -/
theorem mem_weightedGram_support_iff (A : Matrix I E K) (w : E → G) (g : G) :
    g ∈ (weightedGram A w).det.coeff.support ↔
      ∃ s : MinorIndex I E, minorDet A s ≠ 0 ∧ minorWeight w s = g := by
  rw [Finsupp.mem_support_iff, weightedGram_det_coeff, ne_eq, RCLike.ofReal_eq_zero]
  have hnonneg (s : MinorIndex I E) : 0 ≤ RCLike.normSq (minorDet A s) := RCLike.normSq_nonneg _
  have hsum : 0 ≤ ∑ s : MinorIndex I E with minorWeight w s = g, RCLike.normSq (minorDet A s) :=
    Finset.sum_nonneg fun s _ => hnonneg s
  have hpos : (0 < ∑ s : MinorIndex I E with minorWeight w s = g, RCLike.normSq (minorDet A s)) ↔
      ¬ (∑ s : MinorIndex I E with minorWeight w s = g, RCLike.normSq (minorDet A s)) = 0 := by
    simp [lt_iff_le_and_ne, hsum, ne_comm]
  rw [← hpos, Finset.sum_pos_iff_of_nonneg (fun s _ => hnonneg s)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, RCLike.normSq_pos, and_comm]

omit [Fintype E] [DecidableEq E] in
theorem minorDet_ne_zero_iff (A : Matrix I E K) (s : MinorIndex I E) :
    minorDet A s ≠ 0 ↔ LinearIndependent K (fun e : s.val => A.col e.val) := by
  have h := linearIndependent_equiv (R := K) (minorEquiv s) (f := fun e : s.val => A.col e.val)
  change LinearIndependent K (A.submatrix id (minorEmbedding s)).col ↔ _ at h
  unfold minorDet
  rw [← h, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The support consists of the weights of independent column subsets of full row size. -/
theorem weightedGram_support_eq_columnSums (A : Matrix I E K) (w : E → G) :
    ((weightedGram A w).det.coeff.support : Set G) =
      {g | ∃ s : MinorIndex I E, LinearIndependent K (fun e : s.val => A.col e.val) ∧
        minorWeight w s = g} := by
  ext g
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, mem_weightedGram_support_iff, minorDet_ne_zero_iff]

end

end SS3
