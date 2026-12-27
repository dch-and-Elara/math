import Network.Quantization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Network

open Set Filter
open scoped _root_.Topology

abbrev Stream (p : ℕ) := ℕ → Fin p

def SamePrefix {p : ℕ} (x y : Stream p) (j : ℕ) : Prop :=
  ∀ l < j, x l = y l

noncomputable def digitValue {p : ℕ} (ρ : ℝ) (x : Stream p) : ℝ :=
  ∑' l : ℕ, (x l : ℝ) * ρ ^ l

theorem digit_summable {p : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (x : Stream p) :
    Summable (fun l : ℕ => (x l : ℝ) * ρ ^ l) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((summable_geometric_of_lt_one h₀ h₁).mul_left (p : ℝ))
  intro l
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x l).isLt.le) (pow_nonneg h₀ _)

private theorem digit_diff_sum {p : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (x y : Stream p) :
    digitValue ρ x - digitValue ρ y = ∑' l : ℕ, ((x l : ℝ) - (y l : ℝ)) * ρ ^ l := by
  simpa only [digitValue, sub_mul] using
    ((digit_summable h₀ h₁ x).tsum_sub (digit_summable h₀ h₁ y)).symm

private theorem digit_tail {p : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (x y : Stream p) (j : ℕ) :
    |∑' k : ℕ, ((x (k+j) : ℝ) - (y (k+j) : ℝ)) * ρ ^ (k+j)| ≤
      ((p : ℝ) / (1 - ρ)) * ρ ^ j := by
  let f (k : ℕ) := ((x (k+j) : ℝ) - (y (k+j) : ℝ)) * ρ ^ (k+j)
  have hbounds (k : ℕ) : |f k| ≤ ((p : ℝ) * ρ ^ j) * ρ ^ k := by
    have hx : (x (k+j) : ℝ) ≤ p := by exact_mod_cast (x (k+j)).isLt.le
    have hy : (y (k+j) : ℝ) ≤ p := by exact_mod_cast (y (k+j)).isLt.le
    have hx₀ : 0 ≤ (x (k+j) : ℝ) := by positivity
    have hy₀ : 0 ≤ (y (k+j) : ℝ) := by positivity
    have hh : |(x (k+j) : ℝ) - (y (k+j) : ℝ)| ≤ p := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (pow_nonneg h₀ _), pow_add]
    calc
      _ ≤ (p : ℝ) * (ρ ^ k * ρ ^ j) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hs := (summable_geometric_of_lt_one h₀ h₁).mul_left ((p : ℝ) * ρ ^ j)
  have hsf : Summable fun k => |f k| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbounds hs
  calc
    _ ≤ ∑' k, |f k| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hsf))
    _ ≤ _ := hsf.tsum_le_tsum hbounds hs
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one h₀ h₁]; ring

theorem digit_prefix_upper {p : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    {x y : Stream p} {j : ℕ} (hxy : SamePrefix x y j) :
    dist (digitValue ρ x) (digitValue ρ y) ≤ ((p : ℝ) / (1 - ρ)) * ρ ^ j := by
  let f (l : ℕ) := ((x l : ℝ) - (y l : ℝ)) * ρ ^ l
  have hsf : Summable f := by
    simpa only [f, sub_mul] using (digit_summable h₀ h₁ x).sub (digit_summable h₀ h₁ y)
  have hprefix : ∑ k ∈ Finset.range j, f k = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [f, hxy k (Finset.mem_range.mp hk)]
  rw [Real.dist_eq, digit_diff_sum h₀ h₁]
  change |∑' l, f l| ≤ _
  rw [← hsf.sum_add_tsum_nat_add j, hprefix, zero_add]
  exact digit_tail h₀ h₁ x y j

theorem digit_first_gap {p : ℕ} {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hρ : ((p : ℝ) / (1 - ρ)) * ρ ≤ 1 / 2)
    {x y : Stream p} {j : ℕ} (hxy : SamePrefix x y j) (hneq : x j ≠ y j) :
    (1 / 2 : ℝ) * ρ ^ j ≤ dist (digitValue ρ x) (digitValue ρ y) := by
  let f (l : ℕ) := ((x l : ℝ) - (y l : ℝ)) * ρ ^ l
  have hsf : Summable f := by
    simpa only [f, sub_mul] using (digit_summable h₀ h₁ x).sub (digit_summable h₀ h₁ y)
  have hprefix : ∑ k ∈ Finset.range (j+1), f k = f j := by
    rw [Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range j, f k = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [f, hxy k (Finset.mem_range.mp hk)]
    rw [hzero, zero_add]
  have hlead : ρ ^ j ≤ |f j| := by
    have hne : (x j).val ≠ (y j).val := fun h => hneq (Fin.ext h)
    have hh : 1 ≤ |(x j : ℝ) - (y j : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h))]
        have h' : ((x j).val : ℝ) + 1 ≤ (y j).val := by exact_mod_cast (Nat.succ_le_of_lt h)
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have h' : ((y j).val : ℝ) + 1 ≤ (x j).val := by exact_mod_cast (Nat.succ_le_of_lt h)
        linarith
    simpa [f, abs_mul, abs_of_nonneg (pow_nonneg h₀ j)] using
      mul_le_mul_of_nonneg_right hh (pow_nonneg h₀ j)
  have ht : |∑' k, f (k + (j + 1))| ≤ (1 / 2 : ℝ) * ρ ^ j := calc
    _ ≤ ((p : ℝ) / (1 - ρ)) * ρ ^ (j+1) := digit_tail h₀ h₁ x y (j+1)
    _ = (((p : ℝ) / (1 - ρ)) * ρ) * ρ ^ j := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hρ (pow_nonneg h₀ j)
  rw [Real.dist_eq, digit_diff_sum h₀ h₁]
  change _ ≤ |∑' l, f l|
  rw [← hsf.sum_add_tsum_nat_add (j+1), hprefix]
  have htri := abs_sub_abs_le_abs_sub (f j) (-(∑' k, f (k + (j+1))))
  rw [abs_neg, sub_neg_eq_add] at htri
  linarith

theorem digit_disagreement_lower {p : ℕ} {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hρ : ((p : ℝ) / (1 - ρ)) * ρ ≤ 1 / 2)
    {x y : Stream p} {j : ℕ} (hneq : x j ≠ y j) :
    (1 / 2 : ℝ) * ρ ^ j ≤ dist (digitValue ρ x) (digitValue ρ y) := by
  let k := Nat.find (show ∃ k, x k ≠ y k from ⟨j, hneq⟩)
  have hkj : k ≤ j := Nat.find_min' _ hneq
  have hp : SamePrefix x y k := fun l hl => not_not.mp (Nat.find_min _ hl)
  have hne : x k ≠ y k := Nat.find_spec (show ∃ k, x k ≠ y k from ⟨j, hneq⟩)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le h₁.le hkj) (by norm_num)).trans
    (digit_first_gap h₀.le h₁ hρ hp hne)

#print axioms Network.digit_first_gap

end Network
