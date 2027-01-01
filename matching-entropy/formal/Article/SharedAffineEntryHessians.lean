import Article.SharedEntropyCurvatures
import Article.SharedGibbsCovTrace
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact Frechet second derivative of the original scalar entropy entries
on any actual affine real coordinate of the tangent space. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset Filter
open scoped Topology BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem affine_scalar_hessian (f g : ℝ→ℝ) (a c : ℝ) (L : V→L[ℝ]ℝ)
    (h1 : ∀ᶠ t in 𝓝 a,HasDerivAt f (g t) t) (h2 : HasDerivAt g c a) :
    HasFDerivAt (fderiv ℝ (fun y : V=>f (a+L y))) (c • L.smulRight L) 0 := by
  let u (x : V) := a+L x
  have hu (x : V) : HasFDerivAt u L x := by
    simpa only [u,zero_add] using! (hasFDerivAt_const (𝕜:=ℝ) a x).add L.hasFDerivAt
  have hT : Tendsto u (𝓝 (0:V)) (𝓝 a) := by
    have h : Tendsto u (𝓝 (0:V)) (𝓝 (u 0)) := (hu 0).continuousAt
    have he : u 0=a := by simp [u]
    rwa [he] at h
  have hg := (h2.comp_hasFDerivAt_of_eq (0:V) (hu 0) (by simp [u])).smul_const L
  have hScaled : (c • L).smulRight L=c • L.smulRight L := by
    ext x y
    change (c * L x) * L y = c*(L x*L y)
    exact mul_assoc _ _ _
  rw [hScaled] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [hT.eventually h1] with x hx
  exact (hx.comp_hasFDerivAt x (hu x)).fderiv

theorem actual_affine_F_entry_hessian {a : ℝ} (ha : 0<a) (L : V→L[ℝ]ℝ) :
    HasFDerivAt (fderiv ℝ (fun y : V=>entryF (a+L y))) ((-a⁻¹) • L.smulRight L) 0 := by
  apply affine_scalar_hessian entryF (deriv entryF) a (-a⁻¹) L ?_ (entryF_second_hasDerivAt ha)
  filter_upwards [Ioi_mem_nhds ha] with y hy
  rw [(entryF_hasDerivAt hy).deriv]
  exact entryF_hasDerivAt hy

theorem actual_affine_B_entry_hessian {a : ℝ} (ha : a<1) (L : V→L[ℝ]ℝ) :
    HasFDerivAt (fderiv ℝ (fun y : V=>entryB (a+L y))) ((-(1-a)⁻¹) • L.smulRight L) 0 := by
  apply affine_scalar_hessian entryB (deriv entryB) a (-(1-a)⁻¹) L ?_ (entryB_second_hasDerivAt ha)
  filter_upwards [Iio_mem_nhds ha] with y hy
  rw [(entryB_hasDerivAt hy).deriv]
  exact entryB_hasDerivAt hy

variable {J : Type*} [Fintype J] [FiniteDimensional ℝ V]

theorem covariance_trace_rank_one_curvature (v : J→V) (θ : V) (L : V→L[ℝ]ℝ) (c : ℝ) :
    covarianceSecondTrace v θ (c • L.smulRight L) =
      c * ∑ j,finiteGibbs (tangentScores v θ) j * (L (centeredTangent v θ j))^2 := by
  rw [covariance_trace_is_curvature_expectation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [_root_.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

#print axioms affine_scalar_hessian
#print axioms actual_affine_F_entry_hessian
#print axioms actual_affine_B_entry_hessian
#print axioms covariance_trace_rank_one_curvature
end
end MFS.MatroidEntropyGeneral
