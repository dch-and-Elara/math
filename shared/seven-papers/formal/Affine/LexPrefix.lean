import Affine.ProductBoundary

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {P A : Type*} [Fintype P]

/-- All off-diagonal terms in the square are nonnegative when the
    differences have a common sign. No Boolean assumption is needed. -/
theorem mean_square_common_sign (d : P → ℝ) (h : ∀ p q, 0 ≤ d p * d q) :
    (𝔼 p, (d p)^2) / (Fintype.card P : ℝ) ≤ (𝔼 p, d p)^2 := by
  have hs : ∑ p, (d p)^2 ≤ (∑ p, d p)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [pow_two, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun q => d p * d q) (fun q _ => h p q) (mem_univ p)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_div,div_pow,pow_two (Fintype.card P : ℝ)]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem mean_square_one_prefix (d : P → ℝ) (h : ∀ p q, p ≠ q → d p * d q = 0) :
    (𝔼 p, (d p)^2) / (Fintype.card P : ℝ) = (𝔼 p, d p)^2 := by
  classical
  have hs : ∑ p, (d p)^2 = (∑ p, d p)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [pow_two, Finset.mul_sum, Finset.sum_eq_single p]
    · exact fun q _ hq => h p q (Ne.symm hq)
    · simp
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_div,div_pow,hs,
    pow_two (Fintype.card P : ℝ)]

theorem monotone_prefix_difference [LinearOrder A] (F : P → A → ℝ)
    (hm : ∀ p, Monotone (F p)) (a b : A) :
    (𝔼 p, (F p a - F p b)^2) / (Fintype.card P : ℝ) ≤
      ((𝔼 p, F p a) - (𝔼 p, F p b))^2 := by
  rw [← expect_sub_distrib]
  apply mean_square_common_sign
  intro p q
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm p h)) (sub_nonpos.mpr (hm q h))
  · exact mul_nonneg (sub_nonneg.mpr (hm p h)) (sub_nonneg.mpr (hm q h))

/-- On each fixed suffix a Boolean upper interval has at most one
    prefix where varying the next symbol changes its value. -/
theorem lex_boolean_prefix_difference [LinearOrder P] [LinearOrder A] (F : P ×ₗ A → ℝ)
    (hm : Monotone F) (hb : BoolValued F) (a b : A) :
    (𝔼 p, (F (toLex (p,a)) - F (toLex (p,b)))^2) / (Fintype.card P : ℝ) =
      ((𝔼 p, F (toLex (p,a))) - (𝔼 p, F (toLex (p,b))))^2 := by
  rw [← expect_sub_distrib]
  apply mean_square_one_prefix
  have h (p q : P) (hp : p < q) (u v : A) :
      F (toLex (p,u)) ≤ F (toLex (q,v)) :=
    hm (Prod.Lex.toLex_le_toLex.mpr (Or.inl hp))
  have he (p q : P) (hp : p < q) :
      F (toLex (p,a)) = F (toLex (p,b)) ∨ F (toLex (q,a)) = F (toLex (q,b)) := by
    by_cases hsame : F (toLex (p,a)) = F (toLex (p,b))
    · exact Or.inl hsame
    right
    have hu : ∃ u : A, F (toLex (p,u)) = 1 := by
      rcases hb (toLex (p,a)) with ha|ha
      · rcases hb (toLex (p,b)) with h'|h'
        · exact (hsame (ha.trans h'.symm)).elim
        · exact ⟨b,h'⟩
      · exact ⟨a,ha⟩
    obtain ⟨u,hu⟩ := hu
    have hone (v : A) : F (toLex (q,v)) = 1 := by
      rcases hb (toLex (q,v)) with hv|hv
      · have hle := h p q hp u v
        rw [hu,hv] at hle
        norm_num at hle
      · exact hv
    exact (hone a).trans (hone b).symm
  intro p q hp
  rcases lt_or_gt_of_ne hp with h|h
  · rcases he p q h with ht|ht <;> simp [ht]
  · rcases he q p h with ht|ht <;> simp [ht]

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.monotone_prefix_difference
#print axioms Affine.FiniteAlphabet.lex_boolean_prefix_difference
