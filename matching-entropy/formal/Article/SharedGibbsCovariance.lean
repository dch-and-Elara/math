import Article.SharedGibbsExistence

/-! The genuine covariance operator and its exact quadratic form. A ball
in the actual convex support forces strictly positive tangent variance. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {J V : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def centeredTangent (v : J→V) (θ : V) (j : J) : V := v j-tangentGibbsMean v θ

def tangentCovariance (v : J→V) (θ : V) : V→L[ℝ]V :=
  ∑ j,finiteGibbs (tangentScores v θ) j •
    (innerSL ℝ (centeredTangent v θ j)).smulRight (centeredTangent v θ j)

theorem centered_tangent_mean_zero (v : J→V) (θ : V) :
    ∑ j,finiteGibbs (tangentScores v θ) j • centeredTangent v θ j=0 := by
  simp only [centeredTangent,smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,
    finiteGibbs_sum_one,one_smul,tangentGibbsMean,sub_self]

omit [Nonempty J] in
theorem tangent_covariance_quadratic (v : J→V) (θ u : V) :
    ⟪tangentCovariance v θ u,u⟫=
      ∑ j,finiteGibbs (tangentScores v θ) j * ⟪centeredTangent v θ j,u⟫^2 := by
  simp only [tangentCovariance,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,sum_inner,real_inner_smul_left]
  exact Finset.sum_congr rfl fun j _=>by ring

theorem tangent_covariance_strictly_positive (v : J→V) (θ : V) {r : ℝ} (hr : 0<r)
    (hball : Metric.ball (0 : V) r⊆convexHull ℝ (Set.range v)) {u : V} (hu : u≠0) :
    0<⟪tangentCovariance v θ u,u⟫ := by
  rw [tangent_covariance_quadratic]
  let q := finiteGibbs (tangentScores v θ)
  let b (j : J) := ⟪centeredTangent v θ j,u⟫
  have hn (j : J) (_ : j∈(Finset.univ : Finset J)) : 0≤q j*b j^2 :=
    mul_nonneg (finiteGibbs_positive (tangentScores v θ) j).le (sq_nonneg _)
  change 0<∑ j,q j*b j^2
  apply lt_of_le_of_ne (Finset.sum_nonneg hn)
  intro he
  have hz (j : J) : b j=0 := by
    have hT := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hT).resolve_left
      (finiteGibbs_positive (tangentScores v θ) j).ne')
  let μ := tangentGibbsMean v θ
  let L := (innerSL ℝ u).toLinearMap
  have hplane : convexHull ℝ (Set.range v)⊆{z | L z=⟪μ,u⟫} := by
    apply convexHull_min ?_ (convex_hyperplane L.isLinear _)
    rintro _ ⟨j,rfl⟩
    change ⟪u,v j⟫=⟪μ,u⟫
    calc
      ⟪u,v j⟫ = ⟪v j,u⟫ := real_inner_comm _ _
      _ = ⟪μ,u⟫ := sub_eq_zero.mp (by simpa only [b,centeredTangent,inner_sub_left,μ] using hz j)
  have h0 : (0 : V)∈Metric.ball 0 r := by simpa only [Metric.mem_ball,dist_self] using hr
  have hm : ⟪μ,u⟫=0 := by
    have h := hplane (hball h0)
    change ⟪u,0⟫=⟪μ,u⟫ at h
    simpa only [inner_zero_right] using h.symm
  have huN := norm_pos_iff.mpr hu
  let a := r/(2*‖u‖)
  have ha : 0<a := div_pos hr (by positivity)
  have hap : a*‖u‖=r/2 := by dsimp [a]; field_simp
  have hmem : a • u∈Metric.ball (0 : V) r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le,hap]
    linarith only [hr]
  have ht := hplane (hball hmem)
  change ⟪u,a • u⟫=⟪μ,u⟫ at ht
  rw [hm,real_inner_smul_right,real_inner_self_eq_norm_sq] at ht
  exact (mul_pos ha (pow_pos huN 2)).ne' ht

variable [FiniteDimensional ℝ V]

theorem actual_tangent_covariance_equiv (v : J→V) (θ : V) {r : ℝ} (hr : 0<r)
    (hball : Metric.ball (0 : V) r⊆convexHull ℝ (Set.range v)) :
    ∃ A : V≃L[ℝ]V, (A : V→L[ℝ]V)=tangentCovariance v θ := by
  let C := tangentCovariance v θ
  have hI : Function.Injective C := by
    intro u w he
    by_contra h
    have hz : C (u-w)=0 := by rw [map_sub,he,sub_self]
    have hp := tangent_covariance_strictly_positive v θ hr hball (sub_ne_zero.mpr h)
    change 0<⟪C (u-w),u-w⟫ at hp
    rw [hz,inner_zero_left] at hp
    exact (lt_irrefl _ hp)
  let A := LinearEquiv.ofInjectiveEndo C.toLinearMap hI
  exact ⟨A.toContinuousLinearEquiv,by ext u; rfl⟩

#print axioms centered_tangent_mean_zero
#print axioms tangent_covariance_quadratic
#print axioms tangent_covariance_strictly_positive
#print axioms actual_tangent_covariance_equiv
end
end MFS.MatroidEntropyGeneral
