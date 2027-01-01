import Article.SharedGibbsCovTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The weak maximum obstruction uses the actual covariance expectation of
directional second derivatives, not an assumed elliptic theorem. -/
namespace MFS.MatroidEntropyGeneral
open Set Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem scalar_second_nonpos_at_local_max {f : ℝ→ℝ} {a : ℝ}
    (hMax : IsLocalMax f 0) (hNear : ∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ f t)
    (h2 : HasDerivAt (deriv f) a 0) : a≤0 := by
  by_contra! ha
  have h0 := hMax.deriv_eq_zero
  have hSl := (hasDerivAt_iff_tendsto_slope_left_right.mp h2).2.eventually (Ioi_mem_nhds ha)
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ),0<deriv f t := by
    filter_upwards [hSl,self_mem_nhdsWithin] with t ht hp
    change 0<slope (deriv f) 0 t at ht
    rw [slope_def_field,h0,sub_zero,sub_zero] at ht
    exact (div_pos_iff_of_pos_right hp).mp ht
  have hNear' : {t : ℝ | DifferentiableAt ℝ f t ∧ f t≤f 0}∈𝓝 (0:ℝ) := hNear.and hMax
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hNear'
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhdsWithin_iff.mp hPos
  let b := min r s/2
  have hb : 0<b := div_pos (lt_min hr hs) (by positivity)
  have hbR : b<r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left r s)
  have hbS : b<s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right r s)
  have hR' (t : ℝ) (ht : t∈Icc 0 b) : DifferentiableAt ℝ f t ∧ f t≤f 0 := by
    apply hR
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hbR
  have hCont : ContinuousOn f (Icc 0 b) := fun t ht=>(hR' t ht).1.continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ f (Ioo 0 b) :=
    fun t ht=>(hR' t (Ioo_subset_Icc_self ht)).1.differentiableWithinAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hb hCont hDiff
  have hPU : 0<deriv f u := by
    apply hS
    refine ⟨?_,hu.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1.le]
    exact lt_trans hu.2 hbS
  have hfb := (hR' b ⟨hb.le,le_rfl⟩).2
  rw [he,sub_zero] at hPU
  exact (not_lt_of_ge hfb) (sub_pos.mp ((div_pos_iff_of_pos_right hb).mp hPU))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem actual_directional_hessian_local_max_nonpositive {f : V→ℝ} {K : V→L[ℝ](V→L[ℝ]ℝ)}
    (hMax : IsLocalMax f 0) (hNear : ∀ᶠ y in 𝓝 (0:V),DifferentiableAt ℝ f y)
    (hK : HasFDerivAt (fderiv ℝ f) K 0) (u : V) : K u u≤0 := by
  let L : ℝ→L[ℝ]V := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let g (t : ℝ) := f (L t)
  have hT : Tendsto L (𝓝 (0:ℝ)) (𝓝 (0:V)) := by
    have hh : Tendsto L (𝓝 (0:ℝ)) (𝓝 (L 0)) := L.continuous.continuousAt
    rwa [map_zero] at hh
  have hLg (t : ℝ) : HasDerivAt L u t := by
    have hh := (L.hasFDerivAt (x:=t)).hasDerivAt
    simpa only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using hh
  have hmax : IsLocalMax g 0 := by
    have hl : ∀ᶠ t in 𝓝 (0:ℝ), f (L t)≤f 0 := hT.eventually hMax
    change ∀ᶠ t in 𝓝 (0:ℝ),g t≤g 0
    simpa only [g,map_zero] using hl
  have hNearD : ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt g ((fderiv ℝ f (L t)) u) t := by
    filter_upwards [hT.eventually hNear] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hLg t)
  have hK' : HasFDerivAt (fderiv ℝ f) K (L (0:ℝ)) := by rw [map_zero]; exact hK
  have hh := hK'.comp_hasDerivAt (0:ℝ) (hLg (0:ℝ))
  have hEval := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt).comp_hasDerivAt (0:ℝ) hh
  have hg' : HasDerivAt (fun t : ℝ=>(fderiv ℝ f (L t)) u) (K u u) 0 := hEval
  have hEq : deriv g =ᶠ[𝓝 (0:ℝ)] fun t=>(fderiv ℝ f (L t)) u :=
    hNearD.mono fun _ ht=>ht.deriv
  exact scalar_second_nonpos_at_local_max hmax (hNearD.mono fun _ ht=>ht.differentiableAt)
    (hg'.congr_of_eventuallyEq hEq)

variable {J : Type*} [Fintype J] [Nonempty J] [FiniteDimensional ℝ V]

theorem actual_covariance_trace_nonpositive_at_local_max (v : J→V) (θ : V) {f : V→ℝ}
    {K : V→L[ℝ](V→L[ℝ]ℝ)} (hMax : IsLocalMax f 0)
    (hNear : ∀ᶠ y in 𝓝 (0:V),DifferentiableAt ℝ f y)
    (hK : HasFDerivAt (fderiv ℝ f) K 0) :
    covarianceSecondTrace v θ K≤0 := by
  rw [covariance_trace_is_curvature_expectation]
  exact Finset.sum_nonpos fun j _=>mul_nonpos_of_nonneg_of_nonpos (finiteGibbs_positive _ j).le
    (actual_directional_hessian_local_max_nonpositive hMax hNear hK (centeredTangent v θ j))

#print axioms scalar_second_nonpos_at_local_max
#print axioms actual_directional_hessian_local_max_nonpositive
#print axioms actual_covariance_trace_nonpositive_at_local_max
end
end MFS.MatroidEntropyGeneral
