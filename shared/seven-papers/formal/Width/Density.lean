import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Width

/-- A bounded mean gap length bounds the tail of the exact discrete labels.
    This applies independently at every shifted coordinate. -/
theorem long_gap_count {J : Type*} (s : Finset J) (len : J → ℕ) (L : ℕ) :
    (L+1) * (s.filter (fun j => ¬ len j ≤ L)).card ≤ ∑ j ∈ s, len j := by
  classical
  calc
    _ = ∑ _j ∈ s.filter (fun j => ¬ len j ≤ L), (L+1) := by simp [mul_comm]
    _ ≤ ∑ j ∈ s.filter (fun j => ¬ len j ≤ L), len j :=
      Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)

theorem density_of_short_gaps {J : Type*} (s : Finset J) (len : J → ℕ) (n L : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hL : 1 ≤ (δ/2) * (L+1 : ℕ))
    (hlen : ∑ j ∈ s, len j = n)
    (hd : δ * (n + 1 : ℝ) ≤ (s.card : ℝ) + 1) :
    δ/2 * n - 1 ≤ ((s.filter fun j => len j ≤ L).card : ℝ) := by
  classical
  let g := s.filter (fun j => len j ≤ L)
  let b := s.filter (fun j => ¬ len j ≤ L)
  have heq : g.card + b.card = s.card := by
    simpa [g,b] using (Finset.sum_filter_add_sum_filter_not s (fun j => len j ≤ L) (fun _ => (1 : ℕ)))
  have hb := long_gap_count s len L
  rw [hlen] at hb
  have hbr : ((L : ℝ)+1) * (b.card : ℝ) ≤ n := by exact_mod_cast hb
  have hbr' : (b.card : ℝ) ≤ δ / 2 * n := calc
    _ = 1 * (b.card : ℝ) := by ring
    _ ≤ ((δ/2) * ((L : ℝ)+1)) * (b.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (Nat.cast_nonneg _)
    _ = (δ/2) * (((L : ℝ)+1) * (b.card : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbr (by linarith)
  have her : (g.card : ℝ) + (b.card : ℝ) = s.card := by exact_mod_cast heq
  change _ ≤ (g.card : ℝ)
  linarith

/-- Turn a common short-gap loss into a strict exponential rate. Long gaps
    need only the ordinary upper bound. -/
theorem positive_density_product_gap {J : Type*} (s : Finset J)
    (len : J → ℕ) (value : J → ℝ) (n L : ℕ)
    {τ κ δ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hδ : 0 < δ) (hL : 1 ≤ (δ/2) * (L+1 : ℕ))
    (hlen : ∑ j ∈ s, len j = n)
    (hd : δ * (n + 1 : ℝ) ≤ (s.card : ℝ) + 1)
    (hpos : ∀ j ∈ s, 0 ≤ value j)
    (hbound : ∀ j ∈ s, value j ≤ τ ^ len j)
    (hshort : ∀ j ∈ s, len j ≤ L → value j ≤ κ * τ ^ len j) :
    ∏ j ∈ s, value j ≤ κ⁻¹ * (τ * κ ^ (δ/2)) ^ n := by
  classical
  let factor : J → ℝ := fun j => if len j ≤ L then κ else 1
  have hfactor : ∏ j ∈ s, factor j = κ ^ (s.filter fun j => len j ≤ L).card := by
    simp [factor, Finset.prod_ite]
  have hpow : ∏ j ∈ s, τ ^ len j = τ ^ n := by rw [Finset.prod_pow_eq_pow_sum, hlen]
  have hs := density_of_short_gaps s len n L hδ hL hlen hd
  calc
    _ ≤ ∏ j ∈ s, factor j * τ ^ len j := by
      apply Finset.prod_le_prod₀ hpos
      intro j hj
      by_cases hj' : len j ≤ L
      · simpa [factor, hj'] using hshort j hj hj'
      · simpa [factor, hj'] using hbound j hj
    _ = κ ^ (s.filter fun j => len j ≤ L).card * τ ^ n := by
      rw [Finset.prod_mul_distrib, hpow, hfactor]
    _ ≤ κ ^ (δ/2*n-1) * τ ^ n := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hκ hκ₁.le hs) (pow_nonneg hτ.le _)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hκ, Real.rpow_neg_one, mul_pow,
        Real.rpow_mul hκ.le, Real.rpow_natCast]
      ring

end Width

