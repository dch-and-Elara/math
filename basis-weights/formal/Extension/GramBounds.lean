import Extension.GramMatroid
import Extension.TwoSided

/-! Apply the represented two-sided bound to Gram determinant support. -/

namespace SS3

variable {E K G : Type*} [Fintype E] [DecidableEq E] [RCLike K] [AddCommGroup G] {n : ℕ}

/-- The two-sided basis-weight bound for the coefficients of a full-row-rank Gram pencil. -/
theorem weightedGram_support_twoSided_bound (A : Matrix (Fin n) E K) (w : E → G)
    (hRank : rank (colMat A.col) = n) :
    let S := ((weightedGram A w).det.coeff.support : Set G)
    let H := Journal.Weights.periods S
    Nat.card H * (1 + quotientSpread (colMat A.col) (fun e => {w e}) H) ≤ S.ncard := by
  dsimp only
  rw [weightedGram_support_eq_basisSums_colMat A w hRank, ← sums_singletons]
  exact (colMat_linearModel A.col).twoSided
    (fun e => Set.singleton_nonempty (w e)) (fun e => Set.finite_singleton (w e))

end SS3
