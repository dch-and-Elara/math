import Article.Chart

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

open Filter
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {S : Family E} {x : E→ℝ}


namespace Chart
variable [Nonempty S] {T : Chart U S x} {θ : U}

def Trace (T : Chart U S x) (θ : U) (f : U→ℝ) (r : ℝ) :=
    (∀ᶠ y in 𝓝 (0:U),DifferentiableAt ℝ f y) ∧
    ∃ K, HasFDerivAt (fderiv ℝ f) K 0 ∧ covarianceSecondTrace T.u θ K = r

theorem Trace.test {f r} (a : T.Trace θ f r) (h : IsLocalMax f 0) : r ≤ 0 := by
  obtain ⟨m,K,d,rfl⟩ := a
  exact actual_covariance_trace_nonpositive_at_local_max _ _ h m d

omit [Nonempty S] in
theorem Trace.diff {f g b : U→ℝ} {r s t c : ℝ}
    (a : T.Trace θ f r) (h : T.Trace θ g s) (k : T.Trace θ b t) :
    T.Trace θ (fun y => f y-g y-c*b y) (r-s-c*t) := by
  obtain ⟨u,K,m,i⟩ := a
  obtain ⟨v,L,n,j⟩ := h
  obtain ⟨w,M,p,l⟩ := k
  refine ⟨?_,_,hasFDerivAt_fderiv_weighted_difference f g b c 0
    (u.and (v.and w)) m n p,?_⟩
  · filter_upwards [u,v,w] with y a h k
    exact (a.sub h).sub (k.const_mul c)
  rw [actual_covariance_trace_weighted_difference,i,j,l]

omit [Nonempty S] in
theorem Trace.add {f : E→U→ℝ} {r : E→ℝ} {s : Finset E}
    (a : ∀ e∈s,T.Trace θ (f e) (r e)) :
    T.Trace θ (fun y => ∑ e∈s,f e y) (∑ e∈s,r e) := by
  have u : ∀ᶠ y in 𝓝 (0:U),∀ e∈s,DifferentiableAt ℝ (f e) y :=
    (eventually_all_finite s.finite_toSet).mpr fun e he => (a e he).1
  choose! K d w using (fun e he => (a e he).2)
  refine ⟨?_,_,hasFDerivAt_fderiv_finset_sum s f K 0 u d,?_⟩
  · filter_upwards [u] with y g
    exact DifferentiableAt.fun_sum g
  rw [actual_covariance_trace_sum]
  exact sum_congr rfl w

theorem f_trace (a : tangentGibbsMean T.u θ=0) {e} (h : 0 < x e) :
    T.Trace θ (fun y => F (T.lift y e)) (x e-1) := by
  simp only [at_apply]
  refine ⟨?_,_,actual_affine_F_entry_hessian h _,?_⟩
  · have c : Continuous fun y => x e+T.atEdge e y := by fun_prop
    filter_upwards [(c.continuousAt (x:=0)).eventually (Ioi_mem_nhds (a:=0) (by simp [h]))] with y hy
    exact (entryF_hasDerivAt hy).differentiableAt.comp y (f:=fun z => x e + T.atEdge e z) (by fun_prop)
  rw [covariance_trace_rank_one_curvature,T.variance a];field_simp;ring

theorem b_trace (a : tangentGibbsMean T.u θ=0) {e} (h : x e < 1) :
    T.Trace θ (fun y => B (T.lift y e)) (-x e) := by
  simp only [at_apply]
  refine ⟨?_,_,actual_affine_B_entry_hessian h _,?_⟩
  · have c : Continuous fun y => x e+T.atEdge e y := by fun_prop
    filter_upwards [(c.continuousAt (x:=0)).eventually (Iio_mem_nhds (a:=1) (by simp [h]))] with y hy
    exact (entryB_hasDerivAt hy).differentiableAt.comp y (f:=fun z => x e + T.atEdge e z) (by fun_prop)
  rw [covariance_trace_rank_one_curvature,T.variance a]
  have z : 0<1-x e := by linarith
  field_simp

theorem h_trace (T : Chart U S x) (h : (0:U)∈interior (convexHull ℝ (Set.range T.u))) :
    ∃ θ,tangentGibbsMean T.u θ=0 ∧
      T.Trace θ (fun y => H S (T.lift y)) (-(Module.finrank ℝ U:ℝ)) := by
  obtain ⟨θ,A,a,_,b,_,_,c⟩ := actual_interior_gibbs_entropy_and_hessian T.u h
  obtain ⟨r,u,v⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have t := actual_tangent_entropy_differentiable_near_mean T.u θ u v
  rw [a] at t
  simp only [←T.eq_ent]
  exact ⟨θ,a,t,_,c,genuine_entropy_inverse_trace T.u θ A b⟩

end Chart

end
end MatchingEntropy
