import Article.SharedGibbsCovariance
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Derivative of the actual finite Gibbs mean, as the actual covariance
operator. Strict differentiability is proved for the local inverse step. -/
namespace MFS.MatroidEntropyGeneral
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem tangent_logPartition_hasStrictFDerivAt (v : J→V) (θ : V) :
    HasStrictFDerivAt (tangentLogPartition v) (innerSL ℝ (tangentGibbsMean v θ)) θ := by
  have hF : HasStrictFDerivAt (fun q=>finitePartition (tangentScores v q))
      (∑ j,Real.exp (tangentScores v θ j) • innerSL ℝ (v j)) θ := by
    apply HasStrictFDerivAt.fun_sum
    intro j _
    exact ((innerSL ℝ (v j)).hasStrictFDerivAt (x:=θ)).exp
  have h := hF.log (finitePartition_pos (tangentScores v θ)).ne'
  have he := h.hasFDerivAt.unique (tangent_logPartition_hasFDerivAt v θ)
  rw [he] at h
  exact h

theorem exact_exp_gibbs_readout (v : J→V) (θ : V) (j : J) :
    Real.exp (tangentScores v θ j-tangentLogPartition v θ)=finiteGibbs (tangentScores v θ) j := by
  rw [Real.exp_sub,tangentLogPartition,Real.exp_log (finitePartition_pos _)]
  rfl

theorem finite_gibbs_hasStrictFDerivAt (v : J→V) (θ : V) (j : J) :
    HasStrictFDerivAt (fun q=>finiteGibbs (tangentScores v q) j)
      (finiteGibbs (tangentScores v θ) j • innerSL ℝ (centeredTangent v θ j)) θ := by
  have h := (((innerSL ℝ (v j)).hasStrictFDerivAt (x:=θ)).sub
    (tangent_logPartition_hasStrictFDerivAt v θ)).exp
  have he : innerSL ℝ (v j)-innerSL ℝ (tangentGibbsMean v θ)=innerSL ℝ (centeredTangent v θ j) := by
    ext u
    simp only [_root_.sub_apply,innerSL_apply_apply,centeredTangent,inner_sub_left]
  change HasStrictFDerivAt (fun q=>Real.exp (tangentScores v q j-tangentLogPartition v q))
    (Real.exp (tangentScores v θ j-tangentLogPartition v θ) •
      (innerSL ℝ (v j)-innerSL ℝ (tangentGibbsMean v θ))) θ at h
  simpa only [exact_exp_gibbs_readout,he] using h

theorem actual_gibbs_mean_hasStrictFDerivAt (v : J→V) (θ : V) :
    HasStrictFDerivAt (tangentGibbsMean v) (tangentCovariance v θ) θ := by
  let p := finiteGibbs (tangentScores v θ)
  let z := centeredTangent v θ
  let a := tangentGibbsMean v θ
  have h : HasStrictFDerivAt (tangentGibbsMean v)
      (∑ j,(p j • innerSL ℝ (z j)).smulRight (v j)) θ := by
    apply HasStrictFDerivAt.fun_sum
    intro j _
    exact (finite_gibbs_hasStrictFDerivAt v θ j).smul_const (v j)
  have hE : (∑ j,(p j • innerSL ℝ (z j)).smulRight (v j))=tangentCovariance v θ := by
    ext u
    have h0 : ∑ j,p j*⟪z j,u⟫=0 := by
      have hz := congrArg (fun z' : V=>⟪z',u⟫) (centered_tangent_mean_zero v θ)
      simp only [sum_inner,real_inner_smul_left,inner_zero_left,p,z] at hz ⊢
      exact hz
    change (∑ j,(p j • innerSL ℝ (z j)).smulRight (v j)) u =
      (∑ j,p j • (innerSL ℝ (z j)).smulRight (z j)) u
    simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply,smul_eq_mul,innerSL_apply_apply,smul_smul]
    change (∑ j,(p j*⟪z j,u⟫) • v j)=∑ j,(p j*⟪z j,u⟫) • (v j-a)
    rw [show (∑ j,(p j*⟪z j,u⟫) • (v j-a)) =
        (∑ j,(p j*⟪z j,u⟫) • v j)-(∑ j,p j*⟪z j,u⟫) • a by
      simp only [smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]]
    rw [h0,zero_smul,sub_zero]
  rw [hE] at h
  exact h

#print axioms tangent_logPartition_hasStrictFDerivAt
#print axioms finite_gibbs_hasStrictFDerivAt
#print axioms actual_gibbs_mean_hasStrictFDerivAt
end
end MFS.MatroidEntropyGeneral
