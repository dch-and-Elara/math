import Affine.Observation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def walsh (S : Finset ι) (x : Cube ι) : ℝ := ∏ i ∈ S, sign (x i)

@[simp] theorem walsh_empty (x : Cube ι) : walsh ∅ x = 1 := by simp [walsh]
@[simp] theorem walsh_singleton (x : Cube ι) (i : ι) : walsh {i} x = sign (x i) := by simp [walsh]

theorem walsh_flip (S : Finset ι) (x : Cube ι) (i : ι) :
    walsh S (x + axis i) = if i ∈ S then -walsh S x else walsh S x := by
  by_cases hi : i ∈ S
  · have h (y : Cube ι) : walsh S y = sign (y i) * walsh (S.erase i) y :=
      (mul_prod_erase S _ hi).symm
    have he : walsh (S.erase i) (x + axis i) = walsh (S.erase i) x := by
      apply prod_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1]
    rw [ite_eq_left hi, h, h x, he]
    simp
  · rw [ite_eq_right hi]
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hji]

theorem walsh_sq (S : Finset ι) (x : Cube ι) : walsh S x * walsh S x = 1 := by
  rw [walsh, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rcases bit_cases (x i) with h | h <;> simp [h]

noncomputable def walshCoeff (f : Cube ι → ℝ) (S : Finset ι) : ℝ :=
  𝔼 x, f x * walsh S x

theorem walsh_orthogonal_of_mem (S T : Finset ι) {i : ι} (hs : i ∈ S) (ht : i ∉ T) :
    walshCoeff (walsh S) T = 0 := by
  have h := Fintype.expect_equiv (flip i) (fun x => walsh S (x + axis i) * walsh T (x + axis i))
    (fun x => walsh S x * walsh T x) (fun _ => rfl)
  simp only [walsh_flip, ite_eq_left hs, ite_eq_right ht, neg_mul, expect_neg_distrib] at h
  change -walshCoeff (walsh S) T = walshCoeff (walsh S) T at h
  linarith

theorem walsh_orthogonal (S T : Finset ι) :
    walshCoeff (walsh S) T = if S = T then 1 else 0 := by
  by_cases h : S = T
  · subst T
    simp [walshCoeff, walsh_sq]
  · rw [ite_eq_right h]
    by_cases hst : S ⊆ T
    · have hts : ¬ T ⊆ S := fun he => h (Subset.antisymm hst he)
      obtain ⟨j, hjT, hjS⟩ := not_subset.mp hts
      simpa only [walshCoeff, mul_comm] using walsh_orthogonal_of_mem T S hjT hjS
    · obtain ⟨j, hjS, hjT⟩ := not_subset.mp hst
      exact walsh_orthogonal_of_mem S T hjS hjT

noncomputable def coeffLinear (S : Finset ι) : (Cube ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := walshCoeff f S
  map_add' f g := by simp [walshCoeff, Pi.add_apply, add_mul, expect_add_distrib]
  map_smul' c f := by simp [walshCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_expect]

theorem walsh_independent : LinearIndependent ℝ (walsh (ι := ι)) :=
  LinearIndependent.of_pairwise_dual_eq_zero_one _ coeffLinear
    (fun S T h => by
      change walshCoeff (walsh T) S = 0
      rw [walsh_orthogonal, ite_eq_right (Ne.symm h)])
    (fun S => by change walshCoeff (walsh S) S = 1; simp [walsh_orthogonal])

noncomputable def walshBasis : Module.Basis (Finset ι) ℝ (Cube ι → ℝ) :=
  Module.Basis.mk walsh_independent (by
    apply (walsh_independent.span_eq_top_of_card_eq_finrank' ?_).ge
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fun, ZMod.card])

@[simp] theorem walshBasis_apply (S : Finset ι) : walshBasis S = walsh S := by
  simp [walshBasis]

theorem walsh_repr (f : Cube ι → ℝ) (S : Finset ι) : walshBasis.repr f S = walshCoeff f S := by
  have h := congrArg (coeffLinear S) (walshBasis.sum_repr f)
  rw [map_sum] at h
  change (∑ i, coeffLinear S (walshBasis.repr f i • walshBasis i)) = walshCoeff f S at h
  simp only [map_smul, walshBasis_apply] at h
  have he (i : Finset ι) : coeffLinear S (walsh i) = if i = S then 1 else 0 := walsh_orthogonal i S
  simpa [he] using h

theorem walsh_expansion (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ S, walshCoeff f S * walsh S x := by
  have h := congrFun (walshBasis.sum_repr f) x
  simpa [Finset.sum_apply, walsh_repr] using h.symm

theorem parseval (f : Cube ι → ℝ) : (𝔼 x, f x ^ 2) = ∑ S, walshCoeff f S ^ 2 := by
  have h (x : Cube ι) : f x ^ 2 = ∑ S, walshCoeff f S * (f x * walsh S x) := by
    nth_rw 1 [pow_two]
    nth_rw 1 [walsh_expansion f x]
    rw [sum_mul]
    apply sum_congr rfl
    intro S _
    ring
  simp_rw [h, expect_sum_comm, ← mul_expect]
  change (∑ S, walshCoeff f S * walshCoeff f S) = _
  simp [pow_two]

theorem native_splice_in (J : Finset ι) (x : Cube ι) (w : Rest J) (i : ι) (hi : i ∈ J) :
    (nativeSplit J).symm ((nativeSplit J x).1, w) i = x i := by
  simp [nativeSplit, Equiv.piEquivPiSubtypeProd, hi]

theorem native_splice_out (J : Finset ι) (x : Cube ι) (w : Rest J) (i : ι) (hi : i ∉ J) :
    (nativeSplit J).symm ((nativeSplit J x).1, w) i = w ⟨i, hi⟩ := by
  simp [nativeSplit, Equiv.piEquivPiSubtypeProd, hi]

theorem posterior_walsh (J S : Finset ι) (x : Cube ι) :
    posterior J (walsh S) x = if S ⊆ J then walsh S x else 0 := by
  by_cases h : S ⊆ J
  · rw [ite_eq_left h, posterior]
    have he (w : Rest J) : walsh S ((nativeSplit J).symm ((nativeSplit J x).1, w)) = walsh S x :=
      prod_congr rfl (fun i hi => congrArg sign (native_splice_in J x w i (h hi)))
    simp [he]
  · obtain ⟨i, hi, hJ⟩ := not_subset.mp h
    have he (w : Rest J) :
        (nativeSplit J).symm ((nativeSplit J x).1, w + axis ⟨i, hJ⟩) =
        (nativeSplit J).symm ((nativeSplit J x).1, w) + axis i := by
      funext j
      by_cases hj : j ∈ J
      · have hji : j ≠ i := fun e => hJ (e ▸ hj)
        simp [native_splice_in J x _ j hj, hji]
      · simp only [Pi.add_apply, native_splice_out J x _ j hj]
        by_cases hji : j = i
        · subst j; simp
        · have hne : (⟨j, hj⟩ : {j // j ∉ J}) ≠ ⟨i, hJ⟩ :=
            fun e => hji (congrArg Subtype.val e)
          simp [hne, hji]
    have hc := Fintype.expect_equiv (flip (ι := {j // j ∉ J}) ⟨i, hJ⟩)
      (fun w => walsh S ((nativeSplit J).symm ((nativeSplit J x).1, w + axis ⟨i, hJ⟩)))
      (fun w => walsh S ((nativeSplit J).symm ((nativeSplit J x).1, w))) (fun _ => rfl)
    simp only [he, walsh_flip, ite_eq_left hi, expect_neg_distrib] at hc
    change -posterior J (walsh S) x = posterior J (walsh S) x at hc
    rw [ite_eq_right h]
    linarith

theorem posterior_expansion (J : Finset ι) (f : Cube ι → ℝ) (x : Cube ι) :
    posterior J f x = ∑ S, if S ⊆ J then walshCoeff f S * walsh S x else 0 := by
  unfold posterior
  simp_rw [walsh_expansion f ((nativeSplit J).symm ((nativeSplit J x).1, _)),
    expect_sum_comm, ← mul_expect]
  apply sum_congr rfl
  intro S _
  change walshCoeff f S * posterior J (walsh S) x = _
  rw [posterior_walsh]
  split_ifs <;> simp

theorem posterior_coeff (J S : Finset ι) (f : Cube ι → ℝ) :
    walshCoeff (posterior J f) S = if S ⊆ J then walshCoeff f S else 0 := by
  classical
  have he (x : Cube ι) : posterior J f x * walsh S x =
      ∑ T, (if T ⊆ J then walshCoeff f T else 0) * (walsh T x * walsh S x) := by
    rw [posterior_expansion, sum_mul]
    apply sum_congr rfl
    intro T _
    by_cases h : T ⊆ J <;> simp [h, mul_assoc]
  change (𝔼 x, posterior J f x * walsh S x) = _
  simp_rw [he, expect_sum_comm, ← mul_expect]
  change (∑ T, (if T ⊆ J then walshCoeff f T else 0) * walshCoeff (walsh T) S) = _
  simp_rw [walsh_orthogonal]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ h
    simp [h]
  · simp

theorem reveal_parseval (J : Finset ι) (f : Cube ι → ℝ) :
    revealEval J f (fun t => t ^ 2) = ∑ S, if S ⊆ J then walshCoeff f S ^ 2 else 0 := by
  unfold revealEval
  rw [parseval]
  apply sum_congr rfl
  intro S _
  rw [posterior_coeff]
  split_ifs <;> simp

#print axioms reveal_parseval

end Affine


