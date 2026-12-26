import Ensembles.NormalStrategy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace Journal.Gaussian

open MeasureTheory Set UniformSpace
open scoped InnerProductSpace TensorProduct Function ENNReal

theorem WeakLocalPOVM.effect_add_compl {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : WeakLocalPOVM d H) (x : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    P.effect x s + P.effect x sᶜ = 1 := by
  let S (i : ℕ) := if i = 0 then s else if i = 1 then sᶜ else ∅
  have hm : ∀ i, MeasurableSet (S i) := by
    intro i
    dsimp [S]
    split_ifs
    exacts [hs, hs.compl, MeasurableSet.empty]
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    dsimp [Function.onFun, S]
    split_ifs <;> simp_all [disjoint_compl_right, disjoint_compl_left]
  have hu : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ s
    · exact mem_iUnion.2 ⟨0, by simpa [S] using hy⟩
    · exact mem_iUnion.2 ⟨1, by simpa [S] using hy⟩
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  have h := (P.weak_iUnion x S hm hd a b).tsum_eq
  rw [hu, P.total x, tsum_eq_sum (s := {0, 1})] at h
  · simpa [S, inner_add_right] using h
  · intro i hi
    have hn : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
    simp [S, hn.1, hn.2, P.empty]

theorem WeakLocalPOVM.effect_norm_le_one {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WeakLocalPOVM d H) (x : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    ‖P.effect x s‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (P.positive x s hs).nonneg).2
  apply sub_nonneg.mp
  rw [← P.effect_add_compl x hs, add_sub_cancel_left]
  exact (P.positive x sᶜ hs.compl).nonneg

theorem completedEffect_contraction {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖completedEffect A B‖ ≤ 1 := by
  have hT : ‖TensorProduct.mapL A B‖ ≤ 1 :=
    (TensorProduct.norm_mapL_le A B).trans (by
      simpa using mul_le_mul hA hB (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1))
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  refine Completion.induction_on z ?_ (fun v => ?_)
  · exact isClosed_le (completedEffect A B).continuous.norm (continuous_const.mul continuous_norm)
  · rw [completedEffect, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe,
      Completion.norm_coe]
    exact ((TensorProduct.mapL A B).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

#print axioms WeakLocalPOVM.effect_add_compl
#print axioms WeakLocalPOVM.effect_norm_le_one
#print axioms completedEffect_contraction

end Journal.Gaussian
