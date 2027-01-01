import Article.SharedGibbsCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! Actual optimizer for every interior center of the real finite
full-dimensional convex hull, via an explicit coercivity estimate. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem score_le_tangent_logPartition (v : J→V) (θ : V) (j : J) :
    ⟪v j,θ⟫≤tangentLogPartition v θ := by
  rw [←Real.log_exp ⟪v j,θ⟫]
  apply (Real.log_le_log_iff (Real.exp_pos _) (finitePartition_pos (tangentScores v θ))).mpr
  exact Finset.single_le_sum (fun i _ => (Real.exp_pos (tangentScores v θ i)).le) (mem_univ j)

theorem convex_support_score_le (v : J→V) (θ : V) {z : V}
    (hz : z∈convexHull ℝ (Set.range v)) : ⟪z,θ⟫≤tangentLogPartition v θ := by
  let L := (innerSL ℝ θ).toLinearMap
  have h := convexHull_min (𝕜:=ℝ) (t:={u : V | L u≤tangentLogPartition v θ}) ?_
    (convex_halfSpace_le L.isLinear (tangentLogPartition v θ)) hz
  · change ⟪θ,z⟫≤_ at h
    simpa only [real_inner_comm θ z] using h
  · rintro _ ⟨j,rfl⟩
    change ⟪θ,v j⟫≤_
    rw [real_inner_comm]
    exact score_le_tangent_logPartition v θ j

theorem tangent_partition_coercive (v : J→V) {r : ℝ} (hr : 0<r)
    (hball : Metric.ball (0 : V) r⊆convexHull ℝ (Set.range v)) (θ : V) :
    (r/2)*‖θ‖≤tangentLogPartition v θ := by
  by_cases hθ : θ=0
  · subst θ
    simpa using score_le_tangent_logPartition v (0 : V) (Classical.choice (inferInstance : Nonempty J))
  have hn : 0<‖θ‖ := norm_pos_iff.mpr hθ
  let a := r/(2*‖θ‖)
  have ha : 0<a := div_pos hr (by positivity)
  have haN : a*‖θ‖=r/2 := by dsimp [a]; field_simp
  have hmem : a • θ ∈Metric.ball (0 : V) r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le,haN]
    linarith only [hr]
  have h := convex_support_score_le v θ (hball hmem)
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,haN] at h
  exact h

variable [FiniteDimensional ℝ V]

theorem actual_gibbs_zero_mean_exists (v : J→V) {r : ℝ} (hr : 0<r)
    (hball : Metric.ball (0 : V) r⊆convexHull ℝ (Set.range v)) :
    ∃ θ : V,tangentGibbsMean v θ=0 := by
  let f := tangentLogPartition v
  let R := (1+|f 0|)/(r/2)
  have hR : 0<R := div_pos (by positivity) (by positivity)
  have hR' : (r/2)*R=1+|f 0| := by dsimp [R]; field_simp
  have h0 : (0 : V)∈Metric.closedBall 0 R := by simpa only [Metric.mem_closedBall,dist_self] using hR.le
  obtain ⟨θ,hθ,hm⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn ⟨0,h0⟩
    (tangent_logPartition_continuous v).continuousOn
  have hlt : ‖θ‖<R := by
    by_contra! hge
    have hco := tangent_partition_coercive v hr hball θ
    have hmult := mul_le_mul_of_nonneg_left hge (show 0≤r/2 by positivity)
    have hθ0 : f θ≤f 0 := hm h0
    have habs : f 0≤|f 0| := le_abs_self _
    change (r/2)*‖θ‖≤f θ at hco
    linarith only [hco,hmult,hR',hθ0,habs]
  have hθball : θ∈Metric.ball (0 : V) R := by
    simpa only [Metric.mem_ball,dist_zero_right] using hlt
  have hmin := hm.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hθball)
    Metric.ball_subset_closedBall)
  have hzero := hmin.hasFDerivAt_eq_zero (tangent_logPartition_hasFDerivAt v θ)
  refine ⟨θ,?_⟩
  have he := congrArg (fun L : V→L[ℝ]ℝ=>L (tangentGibbsMean v θ)) hzero
  simp only [innerSL_apply_apply,_root_.zero_apply,real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

#print axioms score_le_tangent_logPartition
#print axioms tangent_partition_coercive
#print axioms actual_gibbs_zero_mean_exists
end
end MFS.MatroidEntropyGeneral
