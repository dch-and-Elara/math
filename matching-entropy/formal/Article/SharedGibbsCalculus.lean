import Article.SharedFiniteGibbs
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Literal real derivative of the finite confined log-partition sum. -/
namespace MFS.MatroidEntropyGeneral
open Set Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {J V : Type*} [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def tangentScores (v : J→V) (θ : V) (j : J) : ℝ := ⟪v j,θ⟫

def tangentLogPartition (v : J→V) (θ : V) : ℝ := Real.log (finitePartition (tangentScores v θ))

def tangentGibbsMean (v : J→V) (θ : V) : V := ∑ j,finiteGibbs (tangentScores v θ) j • v j

theorem finite_partition_hasFDerivAt (v : J→V) (θ : V) :
    HasFDerivAt (fun q=>finitePartition (tangentScores v q))
      (∑ j,Real.exp (tangentScores v θ j) • innerSL ℝ (v j)) θ := by
  apply HasFDerivAt.fun_sum
  intro j _
  exact ((innerSL ℝ (v j)).hasFDerivAt (x:=θ)).exp

theorem tangent_logPartition_hasFDerivAt [Nonempty J] (v : J→V) (θ : V) :
    HasFDerivAt (tangentLogPartition v) (innerSL ℝ (tangentGibbsMean v θ)) θ := by
  have h := (finite_partition_hasFDerivAt v θ).log (finitePartition_pos (tangentScores v θ)).ne'
  have he : ((finitePartition (tangentScores v θ))⁻¹ •
         ∑ j,Real.exp (tangentScores v θ j) • innerSL ℝ (v j)) =
      innerSL ℝ (tangentGibbsMean v θ) := by
    ext u
    simp only [tangentGibbsMean,_root_.smul_apply,
      _root_.sum_apply,smul_eq_mul,innerSL_apply_apply,sum_inner,real_inner_smul_left]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [finiteGibbs,div_eq_mul_inv]
    ring
  rw [he] at h
  exact h

theorem tangent_logPartition_continuous [Nonempty J] (v : J→V) :
    Continuous (tangentLogPartition v) :=
  continuous_iff_continuousAt.mpr fun θ=>(tangent_logPartition_hasFDerivAt v θ).continuousAt

theorem tangent_entropy_maximizes_at_its_mean [Nonempty J] (v : J→V) (θ : V)
    (p : J→ℝ) (hp : ∀ j,0≤p j) (h1 : ∑ j,p j=1)
    (hm : ∑ j,p j • v j=tangentGibbsMean v θ) :
    naturalShannon p≤naturalShannon (finiteGibbs (tangentScores v θ)) := by
  apply actual_finite_gibbs_maximizes _ _ hp h1
  unfold tangentGibbsMean at hm
  have h := congrArg (fun u : V=>⟪u, θ⟫) hm
  simp only [sum_inner,real_inner_smul_left,tangentScores] at h ⊢
  exact h

#print axioms finite_partition_hasFDerivAt
#print axioms tangent_logPartition_hasFDerivAt
#print axioms tangent_entropy_maximizes_at_its_mean
end
end MFS.MatroidEntropyGeneral
