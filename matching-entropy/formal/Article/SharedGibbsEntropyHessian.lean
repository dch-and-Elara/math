import Article.SharedGibbsDifferential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Real entropy as an actual maximum on the finite-law fiber, and the
local Legendre calculation in honest inner-product coordinates. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset Filter
open scoped BigOperators RealInnerProductSpace Topology
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def tangentEntropyAt (v : J→V) (x : V) : ℝ :=
  sSup {h | ∃ p : J→ℝ,(∀ j,0≤p j) ∧ (∑ j,p j=1) ∧
    (∑ j,p j • v j=x) ∧ h=naturalShannon p}

def tangentInnerFunctional : V→L[ℝ](V→L[ℝ]ℝ) := innerSL ℝ

theorem tangent_entropy_realized_by_gibbs (v : J→V) (θ : V) :
    tangentEntropyAt v (tangentGibbsMean v θ) =
      tangentLogPartition v θ - ⟪tangentGibbsMean v θ,θ⟫ := by
  let p := finiteGibbs (tangentScores v θ)
  have hg : IsGreatest {h | ∃ q : J→ℝ,(∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      (∑ j,q j • v j=tangentGibbsMean v θ) ∧ h=naturalShannon q} (naturalShannon p) := by
    refine ⟨⟨p,fun j=>(finiteGibbs_positive _ j).le,finiteGibbs_sum_one _,rfl,rfl⟩,?_⟩
    rintro _ ⟨q,hq,h1,hm,rfl⟩
    exact tangent_entropy_maximizes_at_its_mean v θ q hq h1 hm
  change sSup _=_
  rw [hg.csSup_eq,finite_gibbs_entropy_identity]
  simp only [tangentGibbsMean,tangentLogPartition,tangentScores,sum_inner,real_inner_smul_left]

theorem entropy_dual_derivative_from_local_inverse (v : J→V) (g : V→V) {x : V}
    (hRight : ∀ᶠ y in 𝓝 x,tangentGibbsMean v (g y)=y)
    {D : V→L[ℝ]V} (hD : HasFDerivAt g D x) :
    HasFDerivAt (tangentEntropyAt v) (-(innerSL ℝ (g x))) x := by
  have hMean := hRight.self_of_nhds
  have hEq : tangentEntropyAt v =ᶠ[𝓝 x]
      fun y=>tangentLogPartition v (g y)-⟪y,g y⟫ := by
    filter_upwards [hRight] with y hy
    simpa only [hy] using tangent_entropy_realized_by_gibbs v (g y)
  have hΦ := (tangent_logPartition_hasFDerivAt v (g x)).comp x hD
  let L : V→L[ℝ](V→L[ℝ]ℝ) := tangentInnerFunctional
  have hPair := L.hasFDerivAt.clm_apply hD
  have h := hΦ.sub hPair
  have hLin : (innerSL ℝ (tangentGibbsMean v (g x))).comp D -
      ((L x).comp D+L.flip (g x)) = -(innerSL ℝ (g x)) := by
    rw [hMean]
    ext u
    change ⟪x,D u⟫ - (⟪x,D u⟫+⟪u,g x⟫) = -⟪g x,u⟫
    rw [real_inner_comm u (g x)]
    ring
  rw [hLin] at h
  exact h.congr_of_eventuallyEq hEq

variable [FiniteDimensional ℝ V]

theorem actual_entropy_hessian_inverse_covariance (v : J→V) (θ : V) {r : ℝ} (hr : 0<r)
    (hball : Metric.ball (0 : V) r⊆convexHull ℝ (Set.range v)) :
    ∃ A : V≃L[ℝ]V, (A : V→L[ℝ]V)=tangentCovariance v θ ∧
      HasFDerivAt (tangentEntropyAt v) (-(innerSL ℝ θ)) (tangentGibbsMean v θ) ∧
      HasFDerivAt (fderiv ℝ (tangentEntropyAt v))
        (-(tangentInnerFunctional.comp A.symm.toContinuousLinearMap)) (tangentGibbsMean v θ) := by
  obtain ⟨A,hA⟩ := actual_tangent_covariance_equiv v θ hr hball
  let F := tangentGibbsMean v
  have hStrict : HasStrictFDerivAt F (A : V→L[ℝ]V) θ :=
    hA.symm ▸ actual_gibbs_mean_hasStrictFDerivAt v θ
  let e := hStrict.toOpenPartialHomeomorph F
  have heF : (e : V→V)=F := rfl
  have he0 : F θ∈e.target := hStrict.image_mem_toOpenPartialHomeomorph_target
  have hInv0 : e.symm (F θ)=θ := e.left_inv (hStrict.mem_toOpenPartialHomeomorph_source)
  have hGrad (y : V) (hy : y∈e.target) :
      HasFDerivAt (tangentEntropyAt v) (-(innerSL ℝ (e.symm y))) y := by
    obtain ⟨B,hB⟩ := actual_tangent_covariance_equiv v (e.symm y) hr hball
    have hS : HasStrictFDerivAt e (B : V→L[ℝ]V) (e.symm y) := by
      rw [heF,hB]
      exact actual_gibbs_mean_hasStrictFDerivAt v (e.symm y)
    have hInv := (e.hasStrictFDerivAt_symm hy hS).hasFDerivAt
    apply entropy_dual_derivative_from_local_inverse v e.symm ?_ hInv
    filter_upwards [e.open_target.mem_nhds hy] with y' hy'
    exact e.right_inv hy'
  refine ⟨A,hA,?_,?_⟩
  · simpa only [hInv0,F] using hGrad (F θ) he0
  · have hh : HasStrictFDerivAt e (A : V→L[ℝ]V) (e.symm (F θ)) := by
      rw [heF,hInv0]
      exact hStrict
    have h := (e.hasStrictFDerivAt_symm he0 hh).hasFDerivAt
    have hComp := ((tangentInnerFunctional : V→L[ℝ](V→L[ℝ]ℝ)).hasFDerivAt.comp (F θ) h).neg
    apply hComp.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds he0] with y hy
    exact (hGrad y hy).fderiv

#print axioms tangent_entropy_realized_by_gibbs
#print axioms entropy_dual_derivative_from_local_inverse
#print axioms actual_entropy_hessian_inverse_covariance
end
end MFS.MatroidEntropyGeneral
