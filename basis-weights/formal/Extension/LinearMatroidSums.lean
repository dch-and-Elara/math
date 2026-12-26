import Extension.LinearMatroid
import Extension.Bridge

namespace SS3

variable {E K G : Type*} [Field K] [Finite E] [AddCommGroup G] {n : ℕ}

/-- Native matrix basis sums are the abstract basis sums of the column matroid. -/
theorem matrixBasisSums_eq_sums_colMat (v : E → Fin n → K) (W : E → Set G) :
    Journal.Weights.matrixBasisSums v W = sums (colMat v) W :=
  (Journal.Weights.matrixBasisSums_eq v W).trans
    ((columns_of_span_rank (fun X => (colMat_rk v X).symm)).basisSums_eq W)

end SS3
