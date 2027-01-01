import Article.SharedGibbsInterior
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Trace

/-! Actual coordinate-free trace of covariance against a second
differential, and its equivalent expectation of directional curvature. -/
namespace MFS.MatroidEntropyGeneral
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev RealDual := V→L[ℝ]ℝ

def realRieszInverse : RealDual (V:=V)→ₗ[ℝ]V :=
  (InnerProductSpace.toDual ℝ V).symm.toLinearEquiv.toLinearMap

theorem realRieszInverse_readout (L : RealDual (V:=V)) (u : V) :
    ⟪realRieszInverse L,u⟫=L u := by
  rw [←InnerProductSpace.toDual_apply_apply]
  change (InnerProductSpace.toDual ℝ V) ((InnerProductSpace.toDual ℝ V).symm L) u=L u
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem realRieszInverse_innerFunctional (u : V) : realRieszInverse (tangentInnerFunctional u)=u := by
  have h : (InnerProductSpace.toDual ℝ V) u=tangentInnerFunctional u := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply]
    rfl
  rw [←h]
  exact (InnerProductSpace.toDual ℝ V).symm_apply_apply u

def covarianceSecondTrace (v : J→V) (θ : V) (H : V→L[ℝ]RealDual (V:=V)) : ℝ :=
  LinearMap.trace ℝ V ((tangentCovariance v θ).toLinearMap.comp
    (realRieszInverse.comp H.toLinearMap))

omit [Nonempty J] in
theorem covariance_trace_is_curvature_expectation (v : J→V) (θ : V)
    (H : V→L[ℝ]RealDual (V:=V)) :
    covarianceSecondTrace v θ H =
      ∑ j,finiteGibbs (tangentScores v θ) j * H (centeredTangent v θ j) (centeredTangent v θ j) := by
  let p := finiteGibbs (tangentScores v θ)
  let z := centeredTangent v θ
  let P := realRieszInverse.comp H.toLinearMap
  have he : (tangentCovariance v θ).toLinearMap.comp P=
      ∑ j,p j • (((innerSL ℝ (z j)).toLinearMap.comp P).smulRight (z j)) := by
    ext u
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,tangentCovariance,
      _root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,p,z]
  rw [covarianceSecondTrace,show realRieszInverse.comp H.toLinearMap=P from rfl,he,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,LinearMap.trace_smulRight]
  change p j*⟪z j,P (z j)⟫=_
  rw [show ⟪z j,P (z j)⟫=⟪P (z j),z j⟫ from real_inner_comm _ _]
  exact congrArg (p j * ·) (realRieszInverse_readout (H (z j)) (z j))

omit [Nonempty J] in
theorem genuine_entropy_inverse_trace (v : J→V) (θ : V) (A : V≃L[ℝ]V)
    (hA : (A : V→L[ℝ]V)=tangentCovariance v θ) :
    covarianceSecondTrace v θ (-(tangentInnerFunctional.comp A.symm.toContinuousLinearMap)) =
      -(Module.finrank ℝ V:ℝ) := by
  have he : (tangentCovariance v θ).toLinearMap.comp
      (realRieszInverse.comp (-(tangentInnerFunctional.comp A.symm.toContinuousLinearMap)).toLinearMap) =
      -(LinearMap.id : V→ₗ[ℝ]V) := by
    ext u
    rw [←hA]
    change A (realRieszInverse (-tangentInnerFunctional (A.symm u))) = -u
    rw [map_neg,realRieszInverse_innerFunctional,map_neg,A.apply_symm_apply]
  rw [covarianceSecondTrace,he,map_neg,LinearMap.trace_id]

#print axioms realRieszInverse_readout
#print axioms covariance_trace_is_curvature_expectation
#print axioms genuine_entropy_inverse_trace
end
end MFS.MatroidEntropyGeneral
