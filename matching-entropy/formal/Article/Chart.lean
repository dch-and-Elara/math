import Article.Family

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

open Filter
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {S : Family E} {x : E→ℝ}


structure Chart (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (S : Family E)
    (x : E→ℝ) where
  L : U →ₗ[ℝ] (E→ℝ)
  inj : Function.Injective L
  u : S→U
  readout : ∀ j,L (u j)=coord j.val-x

namespace Chart
variable (T : Chart U S x)

def lift (y : U) := x+T.L y
omit [FiniteDimensional ℝ U] in
@[simp] theorem zero : T.lift 0=x := by simp [lift]
theorem continuous : Continuous T.lift := continuous_const.add T.L.continuous_of_finiteDimensional

def atEdge (e : E) : U →L[ℝ] ℝ :=
  ((LinearMap.proj e).comp T.L).toContinuousLinearMap

theorem at_apply (y : U) (e : E) : T.lift y e=x e+T.atEdge e y := rfl

omit [FiniteDimensional ℝ U] in
theorem map {p : S→ℝ} (a : Prob p) :
    T.L (∑ j,p j • T.u j)=mean S p-x := by
  simp only [map_sum,map_smul,T.readout,smul_sub,sum_sub_distrib,
    ←Finset.sum_smul,a.total,one_smul]
  rfl

omit [FiniteDimensional ℝ U] in
theorem same {p : S→ℝ} (a : Prob p) (y : U) :
    ∑ j,p j • T.u j=y ↔ mean S p=T.lift y := by
  rw [←T.inj.eq_iff,T.map a,sub_eq_iff_eq_add',lift]

theorem eq_ent (y : U) : tangentEntropyAt T.u y = H S (T.lift y) := by
  unfold tangentEntropyAt H
  congr 1
  ext t
  constructor
  · rintro ⟨p,a,b,m,g⟩
    exact ⟨p,⟨a,b⟩,(T.same ⟨a,b⟩ y).mp m,g.symm⟩
  rintro ⟨p,h,m,g⟩
  exact ⟨p,h.1,h.2,(T.same h y).mpr m,g.symm⟩

theorem hull_iff (y : U) : y∈convexHull ℝ (Set.range T.u) ↔ T.lift y∈hull S := by
  rw [feasible_hull]
  exact exists_congr fun p => and_congr_right fun h => T.same h y

variable [Nonempty S]
theorem variance {θ : U} (a : tangentGibbsMean T.u θ=0) (e) :
    ∑ j,finiteGibbs (tangentScores T.u θ) j * (T.atEdge e (centeredTangent T.u θ j))^2 =
      x e*(1-x e) := by
  let p := finiteGibbs (tangentScores T.u θ)
  have b : Prob p := ⟨fun i => (finiteGibbs_positive _ i).le,finiteGibbs_sum_one _⟩
  have q := (T.same b 0).mp a
  rw [zero] at q
  have d := congrFun q e
  rw [point] at d
  have r (j : S) : T.atEdge e (centeredTangent T.u θ j) = coord j.val e-x e := by
    rw [centeredTangent,a,sub_zero]
    exact congrFun (T.readout j) e
  have v := finite_bernoulli_variance_from_true_law p (fun j => coord j.val e) b.total
    (fun j => by unfold coord;split <;> simp)
  dsimp only at v
  rw [d] at v
  simp only [r];exact v

end Chart

end
end MatchingEntropy
