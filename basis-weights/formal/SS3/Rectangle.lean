import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! Bounds for finite sums of products of two bounded sequences. -/

open scoped BigOperators

namespace SS3

variable {ι : Type*} [Fintype ι]

/-- The weighted deficit of the `k` largest `a` entries is bounded by the mass outside them. -/
theorem rectangle_deficit_lt (a b : ι → ℕ) {k l n α β : ℕ} (T : Finset ι)
    (hcard : T.card = k) (htop : ∀ i ∈ T, ∀ j ∉ T, a j ≤ a i)
    (ha : ∀ i, a i ≤ l) (hb : ∀ i, b i ≤ n)
    (ha_sum : ∑ i, a i = k * l + α) (hb_sum : ∑ i, b i = k * n + β)
    (hprod : k * l * n < ∑ i, a i * b i) :
    let d := k * l - ∑ i ∈ T, a i
    d * n < (α + d) * β := by
  classical
  let U := Finset.univ \ T
  let d := k * l - ∑ i ∈ T, a i
  let e := ∑ i ∈ T, (n - b i)
  change d * n < (α + d) * β
  have hsplit (f : ι → ℕ) : (∑ i ∈ U, f i) + (∑ i ∈ T, f i) = ∑ i, f i :=
    Finset.sum_sdiff (Finset.subset_univ T)
  have ha_top : (∑ i ∈ T, a i) + d = k * l := by
    apply Nat.add_sub_of_le
    calc
      (∑ i ∈ T, a i) ≤ ∑ _i ∈ T, l := Finset.sum_le_sum fun i _ => ha i
      _ = k * l := by simp [hcard]
  have ha_rest : (∑ i ∈ U, a i) = α + d := by
    have h := (hsplit a).trans ha_sum
    omega
  have hb_top : (∑ i ∈ T, b i) + e = k * n := by
    dsimp only [e]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_const_nat (fun i _ => Nat.add_sub_of_le (hb i)), hcard]
  have hb_rest : (∑ i ∈ U, b i) = β + e := by
    have h := (hsplit b).trans hb_sum
    omega
  -- A maximum outside `T` is a lower bound inside `T`.
  obtain ⟨x, hx, hx_rest, hx_top⟩ :
      ∃ x : ℕ, x ≤ α + d ∧ (∀ i ∈ U, a i ≤ x) ∧ (∀ i ∈ T, x ≤ a i) := by
    by_cases hU : U.Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image U a hU
      refine ⟨a j, ?_, hmax, fun i hi => htop i hi j (Finset.mem_sdiff.mp hj).2⟩
      rw [← ha_rest]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) hj
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hU
      exact ⟨0, Nat.zero_le _, by simp [hempty], fun i _ => Nat.zero_le (a i)⟩
  have htop_prod :
      (∑ i ∈ T, a i * b i) + (∑ i ∈ T, a i * (n - b i)) = (∑ i ∈ T, a i) * n := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Nat.mul_add, Nat.add_sub_of_le (hb i)]
  have hloss : x * e ≤ ∑ i ∈ T, a i * (n - b i) := by
    dsimp only [e]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hx_top i hi)
  have hrest_prod : (∑ i ∈ U, a i * b i) ≤ x * β + x * e := by
    rw [← Nat.mul_add, ← hb_rest, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hx_rest i hi)
  have hfull : (∑ i ∈ T, a i) * n + d * n = k * l * n := by
    rw [← Nat.add_mul, ha_top]
  have hprod_split := hsplit (fun i => a i * b i)
  have hxβ := Nat.mul_le_mul_right β hx
  omega

/-- With remainders at most two and `n ≥ 6`, the `k` largest `a` entries have zero deficit. -/
theorem rectangle_deficit_eq_zero (a b : ι → ℕ) {k l n α β : ℕ} (T : Finset ι)
    (hcard : T.card = k) (htop : ∀ i ∈ T, ∀ j ∉ T, a j ≤ a i)
    (ha : ∀ i, a i ≤ l) (hb : ∀ i, b i ≤ n)
    (ha_sum : ∑ i, a i = k * l + α) (hb_sum : ∑ i, b i = k * n + β)
    (hα : α ≤ 2) (hβ : β ≤ 2) (hn : 6 ≤ n) (hprod : k * l * n < ∑ i, a i * b i) :
    k * l - ∑ i ∈ T, a i = 0 := by
  let d := k * l - ∑ i ∈ T, a i
  change d = 0
  have h : d * n < (α + d) * β :=
    rectangle_deficit_lt a b T hcard htop ha hb ha_sum hb_sum hprod
  have hleft : d * 6 ≤ d * n := Nat.mul_le_mul_left d hn
  have hright : (α + d) * β ≤ (2 + d) * 2 :=
    Nat.mul_le_mul (Nat.add_le_add_right hα d) hβ
  omega

/-- Sorting by descending `a` and taking the first `k` entries gives a top finset of size `k`. -/
theorem exists_top_finset (a : ι → ℕ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ T : Finset ι, T.card = k ∧ ∀ i ∈ T, ∀ j ∉ T, a j ≤ a i := by
  classical
  let all := (Finset.univ : Finset ι).toList
  let sorted := all.mergeSort (fun i j => decide (a j ≤ a i))
  have hsorted : sorted.Pairwise (fun i j => a j ≤ a i) := by
    simpa only [sorted, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun i j => decide (a j ≤ a i))
        (by intro i j m; simp only [decide_eq_true_eq]; exact fun hij hjm => hjm.trans hij)
        (by intro i j; simp [le_total]) all)
  have hlength : sorted.length = Fintype.card ι := by simp [sorted, all]
  have hnodup : sorted.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  refine ⟨(sorted.take k).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, hlength, Nat.min_eq_left hk]
  · intro i hi j hj
    rw [List.mem_toFinset] at hi hj
    have hj_all : j ∈ sorted.take k ++ sorted.drop k := by
      simp [List.take_append_drop, sorted, all]
    have hj_drop : j ∈ sorted.drop k := (List.mem_append.mp hj_all).resolve_left hj
    have hsplit : (sorted.take k ++ sorted.drop k).Pairwise (fun i j => a j ≤ a i) := by
      rwa [List.take_append_drop]
    exact (List.pairwise_append.mp hsplit).2.2 i hi j hj_drop

end SS3
