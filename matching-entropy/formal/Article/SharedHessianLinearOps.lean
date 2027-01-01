import Article.SharedAffineEntryHessians

/-! Local second differentials distribute over actual finite sums and
weighted differences; trace linearity is for the same covariance. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset Filter
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type*}

theorem hasFDerivAt_fderiv_finset_sum (T : Finset I) (F : I→V→ℝ)
    (K : I→(V→L[ℝ](V→L[ℝ]ℝ))) (x : V)
    (hNear : ∀ᶠ y in 𝓝 x,∀ i∈T,DifferentiableAt ℝ (F i) y)
    (hD : ∀ i∈T,HasFDerivAt (fderiv ℝ (F i)) (K i) x) :
    HasFDerivAt (fderiv ℝ (fun y=>∑ i∈T,F i y)) (∑ i∈T,K i) x := by
  have h := HasFDerivAt.fun_sum hD
  apply h.congr_of_eventuallyEq
  filter_upwards [hNear] with y hy
  exact (HasFDerivAt.fun_sum (fun i hi=>(hy i hi).hasFDerivAt)).fderiv

theorem hasFDerivAt_fderiv_weighted_difference (F H B : V→ℝ) (c : ℝ) (x : V)
    (hNear : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ H y ∧ DifferentiableAt ℝ B y)
    {KF KH KB : V→L[ℝ](V→L[ℝ]ℝ)}
    (hF : HasFDerivAt (fderiv ℝ F) KF x) (hH : HasFDerivAt (fderiv ℝ H) KH x)
    (hB : HasFDerivAt (fderiv ℝ B) KB x) :
    HasFDerivAt (fderiv ℝ (fun y=>F y-H y-c*B y)) (KF-KH-c • KB) x := by
  have h := (hF.sub hH).sub (hB.const_smul c)
  apply h.congr_of_eventuallyEq
  filter_upwards [hNear] with y hy
  have hh := (hy.1.hasFDerivAt.sub hy.2.1.hasFDerivAt).sub (hy.2.2.hasFDerivAt.const_smul c)
  exact hh.fderiv

variable {J : Type*} [Fintype J] [FiniteDimensional ℝ V]

theorem actual_covariance_trace_sum (v : J→V) (θ : V) (T : Finset I)
    (K : I→V→L[ℝ](V→L[ℝ]ℝ)) :
    covarianceSecondTrace v θ (∑ i∈T,K i)=∑ i∈T,covarianceSecondTrace v θ (K i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [covariance_trace_is_curvature_expectation]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,←ih]
    simp only [covariance_trace_is_curvature_expectation,_root_.add_apply,
      mul_add,Finset.sum_add_distrib]

theorem actual_covariance_trace_weighted_difference (v : J→V) (θ : V)
    (KF KH KB : V→L[ℝ](V→L[ℝ]ℝ)) (c : ℝ) :
    covarianceSecondTrace v θ (KF-KH-c • KB)=
      covarianceSecondTrace v θ KF-covarianceSecondTrace v θ KH-c*covarianceSecondTrace v θ KB := by
  simp only [covariance_trace_is_curvature_expectation,_root_.sub_apply,
    _root_.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem actual_covariance_trace_smul (v : J→V) (θ : V)
    (K : V→L[ℝ](V→L[ℝ]ℝ)) (c : ℝ) :
    covarianceSecondTrace v θ (c • K)=c*covarianceSecondTrace v θ K := by
  simp only [covariance_trace_is_curvature_expectation,_root_.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring

#print axioms hasFDerivAt_fderiv_finset_sum
#print axioms hasFDerivAt_fderiv_weighted_difference
#print axioms actual_covariance_trace_sum
#print axioms actual_covariance_trace_weighted_difference
#print axioms actual_covariance_trace_smul
end
end MFS.MatroidEntropyGeneral
