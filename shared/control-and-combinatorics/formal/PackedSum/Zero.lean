import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find

namespace Journal.Packed

open scoped BigOperators

private theorem sum_by_exponent {ι : Type} [Fintype ι] {R : Type} [Semiring R]
    (n : ι → ℕ) (a : ι → R) (x : ℕ → R) :
    (∑ i, a i * x (n i)) =
      ∑ k ∈ Finset.univ.image n, (∑ i ∈ Finset.univ with n i = k, a i) * x k := by
  classical
  calc
    _ = ∑ k ∈ Finset.univ.image n, ∑ i ∈ Finset.univ with n i = k, a i * x (n i) :=
      (Finset.sum_fiberwise_of_maps_to (g := n) (fun i hi => Finset.mem_image_of_mem n hi) _).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])

/-- A zero packed sum with total coefficient magnitude below the base has
zero coefficient at every exponent, even when exponents repeat. -/
theorem eval_zero {ι : Type} [Fintype ι] (a : ι → ℤ) (n : ι → ℕ) (x : ℕ → ℝ) (B : ℤ)
    (hB : 1 < B) (hn : ∑ i, |a i| < B) (hz : ∑ i, a i * B ^ (n i) = 0) :
    ∑ i, (a i : ℝ) * x (n i) = 0 := by
  classical
  let s := Finset.univ.image n
  let c (k : ℕ) : ℤ := ∑ i ∈ Finset.univ with n i = k, a i
  have hc_bound (k : ℕ) : |c k| < B := by
    apply (Finset.abs_sum_le_sum_abs a (Finset.univ.filter (fun i => n i = k))).trans_lt
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => abs_nonneg (a i))).trans_lt hn
  have hc_zero (k : ℕ) : c k = 0 := by
    by_contra hk
    have hex : ∃ j, c j ≠ 0 := ⟨k, hk⟩
    let m := Nat.find hex
    have hm : c m ≠ 0 := Nat.find_spec hex
    have hbelow {j : ℕ} (hj : j < m) : c j = 0 := by
      by_contra hjc
      exact Nat.find_min hex hj hjc
    have hm_mem : m ∈ s := by
      by_contra hms
      apply hm
      refine Finset.sum_eq_zero (fun i hi => ?_)
      obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
      exact (hms (Finset.mem_image.mpr ⟨i, hi', he⟩)).elim
    have hgrouped : ∑ j ∈ s, c j * B ^ j = 0 :=
      (sum_by_exponent n a (B ^ ·)).symm.trans hz
    let b (j : ℕ) : ℤ := c j * B ^ (j - m)
    have hshift (j : ℕ) : c j * B ^ j = B ^ m * b j := by
      by_cases hj : m ≤ j
      · calc
          c j * B ^ j = c j * B ^ (m + (j - m)) := by rw [Nat.add_sub_of_le hj]
          _ = B ^ m * b j := by simp only [pow_add, b]; ring
      · simp [b, hbelow (Nat.lt_of_not_ge hj)]
    simp_rw [hshift] at hgrouped
    rw [← Finset.mul_sum] at hgrouped
    have hB0 : B ≠ 0 := by omega
    have hshifted := (mul_eq_zero.mp hgrouped).resolve_left (pow_ne_zero m hB0)
    have hdvd : B ∣ ∑ j ∈ s.erase m, b j := by
      apply Finset.dvd_sum
      intro j hj
      have hne : j ≠ m := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hne with hj | hj
      · simp [b, hbelow hj]
      · exact dvd_mul_of_dvd_right (dvd_pow_self B (Nat.sub_ne_zero_of_lt hj)) (c j)
    have he : (∑ j ∈ s.erase m, b j) + c m = 0 := by
      have ht := Finset.sum_erase_add s b hm_mem
      have hb : b m = c m := by simp [b]
      rw [hb, hshifted] at ht
      exact ht
    have hcdvd : B ∣ c m := by
      have he' : c m = -(∑ j ∈ s.erase m, b j) := by omega
      rw [he', dvd_neg]
      exact hdvd
    have hcz : |c m| = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hc_bound m)
      ((dvd_abs B (c m)).mpr hcdvd)
    exact hm (abs_eq_zero.mp hcz)
  rw [sum_by_exponent n (fun i => (a i : ℝ)) x]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [← Int.cast_sum]
  change (c k : ℝ) * x k = 0
  simp [hc_zero k]

#print axioms eval_zero

end Journal.Packed
