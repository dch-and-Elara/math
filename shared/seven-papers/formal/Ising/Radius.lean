import Ising.Upper

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectralRadius_matrixOp (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (spectralRadius ℝ (matrixOp M)).toReal = matrixNorm M := by
  have hT : IsSelfAdjoint (matrixOp M) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)
  rw [ContinuousLinearMap.spectralRadius_eq_eNorm _ hT, matrixNorm]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

theorem ising_weighted_spectralRadius (J : Interaction V)
    (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ) :
    jointClue (gibbs J g B η) q f ≤
      min 1 ((spectralRadius ℝ (matrixOp (weighted (correlationMatrix J) (reveal q)))).toReal) := by
  rw [spectralRadius_matrixOp (weighted (correlationMatrix J) (reveal q))
    (weighted_hermitian _ _ (corr_symm J))]
  exact ising_weighted_clue J hd hc g q f

end Ising
