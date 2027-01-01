import Article.SharedGibbsEntropyHessian
import Mathlib

/-! Joined Gibbs existence, covariance inverse and actual Shannon optimum
in centered real coordinates. A later application must supply the actual
affine chart and its Bernoulli coordinate readouts. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem actual_interior_gibbs_entropy_and_hessian (v : J→V) (h : (0:V)∈interior (convexHull ℝ (Set.range v))) :
    ∃ (θ : V) (A : V≃L[ℝ]V),tangentGibbsMean v θ=0 ∧
      tangentEntropyAt v 0=tangentLogPartition v θ ∧
      (A : V→L[ℝ]V)=tangentCovariance v θ ∧
      (∀ u≠0,0<⟪tangentCovariance v θ u,u⟫) ∧
      HasFDerivAt (tangentEntropyAt v) (-(innerSL ℝ θ)) 0 ∧
      HasFDerivAt (fderiv ℝ (tangentEntropyAt v))
        (-(tangentInnerFunctional.comp A.symm.toContinuousLinearMap)) 0 := by
  obtain ⟨r,hr,hrI⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h
  have hrC : Metric.ball (0 : V) r⊆convexHull ℝ (Set.range v) := hrI.trans interior_subset
  obtain ⟨θ,hθ⟩ := actual_gibbs_zero_mean_exists v hr hrC
  obtain ⟨A,hA,hgrad,hH⟩ := actual_entropy_hessian_inverse_covariance v θ hr hrC
  have hval := tangent_entropy_realized_by_gibbs v θ
  rw [hθ,inner_zero_left,sub_zero] at hval
  exact ⟨θ,A,hθ,hval,hA,fun _ hu=>tangent_covariance_strictly_positive v θ hr hrC hu,
    hθ ▸ hgrad,hθ ▸ hH⟩

omit [Nonempty J] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem finite_bernoulli_variance_from_true_law (q b : J→ℝ) (h1 : ∑ j,q j=1)
    (h01 : ∀ j,b j=0∨b j=1) :
    let x := ∑ j,q j*b j
    ∑ j,q j*(b j-x)^2=x*(1-x) := by
  dsimp only
  let x := ∑ j,q j*b j
  change ∑ j,q j*(b j-x)^2=x*(1-x)
  have hb2 (j : J) : b j^2=b j := by rcases h01 j with h|h <;> simp [h]
  calc
    _ = ∑ j,(q j*b j - (2*x)*(q j*b j) + x^2*q j) := by
      apply sum_congr rfl
      intro j _
      have he := congrArg (fun u : ℝ=>q j*u) (hb2 j)
      nlinarith only [he]
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,h1]
      change x-(2*x)*x+x^2*1=_
      ring

#print axioms actual_interior_gibbs_entropy_and_hessian
#print axioms finite_bernoulli_variance_from_true_law
end
end MFS.MatroidEntropyGeneral
