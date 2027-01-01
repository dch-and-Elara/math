import Article.SharedGibbsInterior

/-! The actual entropy is differentiable throughout a neighborhood of
the chosen interior mean, which justifies summing local Hessians. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset Matroid Filter
open scoped BigOperators RealInnerProductSpace Topology
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem actual_tangent_entropy_differentiable_near_mean (v : J→V) (θ : V) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0:V) r⊆convexHull ℝ (Set.range v)) :
    ∀ᶠ y in 𝓝 (tangentGibbsMean v θ),DifferentiableAt ℝ (tangentEntropyAt v) y := by
  obtain ⟨A,hA⟩ := actual_tangent_covariance_equiv v θ hr hball
  let F := tangentGibbsMean v
  have hF : HasStrictFDerivAt F (A : V→L[ℝ]V) θ := by
    rw [hA]
    exact actual_gibbs_mean_hasStrictFDerivAt v θ
  let g := hF.toOpenPartialHomeomorph F
  have hG : (g : V→V)=F := rfl
  have hg : F θ∈g.target := hF.image_mem_toOpenPartialHomeomorph_target
  filter_upwards [g.open_target.mem_nhds hg] with y hy
  obtain ⟨B,hB⟩ := actual_tangent_covariance_equiv v (g.symm y) hr hball
  have hS : HasStrictFDerivAt g (B : V→L[ℝ]V) (g.symm y) := by
    rw [hG,hB]
    exact actual_gibbs_mean_hasStrictFDerivAt v (g.symm y)
  have hInv := (g.hasStrictFDerivAt_symm hy hS).hasFDerivAt
  apply (entropy_dual_derivative_from_local_inverse v g.symm ?_ hInv).differentiableAt
  filter_upwards [g.open_target.mem_nhds hy] with y' hy'
  exact g.right_inv hy'

end
end MFS.MatroidEntropyGeneral
