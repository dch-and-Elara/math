import Affine.BandChange
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Boolean (f : Cube ι → ℝ) := ∀ x, f x * f x = 1

def diff (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :=
  (f x - f (x+axis i)) / 2 * ch (axis i) x

lemma ft_diff (f : Cube ι → ℝ) (i : ι) (u : Cube ι) :
    ft (diff f i) u = if u i = 0 then ft f (u+axis i) else 0 := by
  let v := u + axis i
  have hp : (𝔼 x, f (x+axis i) * ch v x) = ft f v * eps (v i) := by
    rw [ft, expect_mul]
    apply Fintype.expect_equiv (Equiv.addRight (axis i))
    intro x
    change _ = f (x+axis i) * ch v (x+axis i) * _
    rw [ch_add_right, ch_axis]
    rcases bit_cases (v i) with h|h <;> simp [h]
  have he (x : Cube ι) : diff f i x * ch u x =
      (f x * ch v x - f (x+axis i) * ch v x) * (1/2) := by
    rw [diff, show v = u+axis i from rfl, ch_add]; ring
  unfold ft
  simp_rw [he, ← expect_mul, expect_sub_distrib, hp]
  change (ft f v - ft f v * _) * _ = if _ then ft f v else _
  have hv : v i = u i + 1 := by simp [v]
  rcases bit_cases (u i) with h|h <;> simp [hv,h]
  ring

lemma diff_low {f : Cube ι → ℝ} {k : ℕ} (h : DegreeLE f k) (i : ι) :
    DegreeLE (diff f i) (k-1) := by
  intro u hu
  rw [ft_diff] at hu
  split at hu
  · rename_i hi
    have hs : sites (u+axis i) = insert i (sites u) := by
      ext j
      by_cases hj : j=i
      · simp [hj,hi]
      simp [axis, hj]
    have := h _ hu
    rw [wt, hs, card_insert_of_notMem (by simp [hi])] at this
    exact Nat.le_sub_one_of_lt this
  · contradiction

lemma diff_active {f : Cube ι → ℝ} {u : Cube ι} {i : ι}
    (hu : ft f u ≠ 0) (hi : i ∈ sites u) : ft (diff f i) (u+axis i) ≠ 0 := by
  have h := (bit_cases (u i)).resolve_left (mem_sites.mp hi)
  simpa [ft_diff,h,add_assoc] using hu

def nz (y : ℝ) : ℝ := if y = 0 then 0 else 1

lemma min_support {k : ℕ} {f : Cube ι → ℝ} (h : DegreeLE f k)
    {u : Cube ι} (hu : ft f u ≠ 0) : 1 ≤ 2^k * 𝔼 x, nz (f x) := by
  induction k generalizing f u with
  | zero =>
    have hz : ∀ v, v ≠ 0 → ft f v = 0 := by
      intro v hv
      by_contra hn
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h v hn : (sites v).card ≤ 0))
      exact hv ((sum_axes v).symm.trans (by simp [he]))
    have hn : ∀ x, f x ≠ 0 := by
      intro x
      have he : u = 0 := by by_contra h'; exact hu (hz _ h')
      rw [expansion f x, sum_eq_single 0]
      · simpa [he] using hu
      · intro v _ hv; rw [hz _ hv, zero_mul]
      · simp
    simp [nz, hn]
  | succ k ih =>
    by_cases hc : ∃ v, ft f v ≠ 0 ∧ (sites v).Nonempty
    · obtain ⟨v,hv,i,hi⟩ := hc
      have hm := ih (diff_low h i) (diff_active hv hi)
      have he : (𝔼 x, nz (diff f i x)) ≤ 2 * 𝔼 x, nz (f x) := by
        have eq := Fintype.expect_equiv (Equiv.addRight (axis i))
          (fun x => nz (f (x+axis i))) (fun x => nz (f x)) (fun _ => rfl)
        rw [two_mul, ← eq] -- restore one copy below
        nth_rw 1 [eq]
        rw [← expect_add_distrib]
        apply expect_le_expect
        intro x _
        by_cases hx : f x = 0 <;> by_cases hy : f (x+axis i) = 0 <;>
          simp [nz,diff,hx,hy] <;> split <;> norm_num
      rw [pow_succ, mul_assoc]
      exact hm.trans (mul_le_mul_of_nonneg_left he (by positivity))
    · have hn : DegreeLE f k := by
        intro v hv
        have hne : ¬ (sites v).Nonempty := fun hh => hc ⟨_,hv,hh⟩
        simp [wt, not_nonempty_iff_eq_empty.mp hne]
      rw [pow_succ', mul_assoc]
      linarith [ih hn hu]

lemma squared_mean (f : Cube ι → ℝ) :
    (𝔼 x, f x * f x) = ∑ u, ft f u * ft f u := by
  calc
    _ = 𝔼 x, (∑ u, ft f u * ch u x) * f x := by
      apply expect_congr rfl
      intro x _
      rw [← expansion]
    _ = _ := by
      simp only [sum_mul, mul_assoc, mul_comm (ch _ _) (f _), expect_sum_comm,
        ← mul_expect, ft]

lemma influence (f : Cube ι → ℝ) (hf : Boolean f) (i : ι) :
    (𝔼 x, nz (diff f i x)) = ∑ u, if i ∈ sites u then ft f u * ft f u else 0 := by
  have he (x : Cube ι) : nz (diff f i x) = diff f i x * diff f i x := by
    by_cases hh : f x = f (x+axis i)
    · simp [nz, diff, hh]
    have ht : f x + f (x+axis i) = 0 := by
      apply (mul_eq_zero.mp (show (f x - f (x+axis i)) * (f x + f (x+axis i)) = 0 by
        nlinarith [hf x, hf (x+axis i)])).resolve_left (sub_ne_zero.mpr hh)
    have hne : diff f i x ≠ 0 :=
      mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hh) (by norm_num)) (ch_ne _ _)
    rw [nz, ite_eq_right hne, diff, mul_mul_mul_comm, ch_sq, mul_one, eq_neg_of_add_eq_zero_left ht]
    nlinarith [hf (x+axis i)]
  simp_rw [he, squared_mean]
  apply Fintype.sum_equiv (Equiv.addRight (axis i))
  intro u
  change _ = if i ∈ sites (u+axis i) then _ else _
  rcases bit_cases (u i) with h|h <;> simp [ft_diff,h]

/-- Nisan–Szegedy's relevant-coordinate estimate in the spectral convention. -/
theorem junta {k : ℕ} {f : Cube ι → ℝ} (hf : Boolean f) (h : DegreeLE f k) :
    ∃ J : Finset ι, J.card ≤ k * 2^(k-1) ∧ ∀ u, ft f u ≠ 0 → sites u ⊆ J := by
  classical
  let J := univ.filter fun i => ∃ u, ft f u ≠ 0 ∧ i ∈ sites u
  refine ⟨J, ?_, fun u hu i hi => mem_filter.mpr ⟨mem_univ _,u,hu,hi⟩⟩
  have he : ∑ u, ft f u * ft f u = 1 := by rw [← squared_mean]; simp [show ∀ x, f x * f x = 1 from hf]
  have hle : (J.card : ℝ) ≤ (k:ℝ) * 2^(k-1) := by
    calc
      _ = ∑ _i ∈ J, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ J, 2^(k-1) * 𝔼 x, nz (diff f i x) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨u,hu,hui⟩ := (mem_filter.mp hi).2
        exact min_support (diff_low h i) (diff_active hu hui)
      _ = 2^(k-1) * ∑ u, ∑ i ∈ J, if i ∈ sites u then ft f u * ft f u else 0 := by
        simp_rw [influence f hf, ← mul_sum]
        rw [sum_comm]
      _ ≤ 2^(k-1) * ∑ u, (k:ℝ) * (ft f u * ft f u) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro u _
        by_cases hu : ft f u = 0
        · simp [hu]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
        exact_mod_cast (card_le_card (show J.filter (· ∈ sites u) ⊆ sites u from
          fun _ hi => (mem_filter.mp hi).2)).trans (h u hu)
      _ = _ := by rw [← mul_sum, he, mul_one, mul_comm]
  exact_mod_cast hle

#print axioms junta

end
end Affine.Band
