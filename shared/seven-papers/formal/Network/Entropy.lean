import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Network

open Finset

/-- Shannon entropy in nats. Dividing by `Real.log 2` gives bits, including
    the convention that an atom of mass zero contributes zero. -/
noncomputable def shannon {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

noncomputable def shannonBits {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  shannon p / Real.log 2

theorem negMulLog_sum_nonneg {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hs : ∑ i ∈ S, p i = 1) :
    0 ≤ ∑ i ∈ S, Real.negMulLog (p i) := by
  apply sum_nonneg
  intro i hi
  apply Real.negMulLog_nonneg (hp i hi)
  rw [← hs]
  exact single_le_sum hp hi

theorem negMulLog_sum_le_log_card {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hs : ∑ i ∈ S, p i = 1) :
    ∑ i ∈ S, Real.negMulLog (p i) ≤ Real.log S.card := by
  have hS : 0 < S.card := card_pos.mpr (ne_empty_iff_nonempty.mp (by
    intro h
    simp [h] at hs))
  let m : ℝ := S.card
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hS
  have hpoint (i : ι) (hi : i ∈ S) :
      m * Real.negMulLog (p i) ≤ 1 - m*p i - p i*Real.negMulLog m := by
    have h := Real.negMulLog_le_one_sub_self (mul_nonneg hm.le (hp i hi))
    rw [Real.negMulLog_mul] at h
    linarith
  have hsum := sum_le_sum hpoint
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← sum_mul, hs, one_mul] at hsum
  change m * (∑ i ∈ S, Real.negMulLog (p i)) ≤ m - m - Real.negMulLog m at hsum
  rw [sub_self, zero_sub, Real.negMulLog_eq_neg, neg_neg] at hsum
  apply le_of_mul_le_mul_left _ hm
  simpa only [Real.negMulLog_eq_neg] using hsum

section Marginal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def fiberFinset (f : ι → κ) (j : κ) : Finset ι := univ.filter (fun i => f i = j)

omit [Fintype κ] in
@[simp] theorem mem_fiberFinset (f : ι → κ) (j : κ) (i : ι) :
    i ∈ fiberFinset f j ↔ f i = j := by
  exact mem_filter.trans (by simp)

noncomputable def marginalMass (p : ι → ℝ) (f : ι → κ) (j : κ) : ℝ :=
  ∑ i ∈ fiberFinset f j, p i

noncomputable def fiberEntropy (p : ι → ℝ) (f : ι → κ) (j : κ) : ℝ :=
  ∑ i ∈ fiberFinset f j, Real.negMulLog (p i / marginalMass p f j)

theorem marginalMass_sum (p : ι → ℝ) (f : ι → κ) :
    ∑ j, marginalMass p f j = ∑ i, p i := by
  simp only [marginalMass, fiberFinset]
  exact sum_fiberwise univ f p

omit [Fintype κ] in
theorem marginalMass_nonneg (p : ι → ℝ) (f : ι → κ) (hp : ∀ i, 0 ≤ p i) (j : κ) :
    0 ≤ marginalMass p f j := sum_nonneg fun i _ => hp i

omit [Fintype κ] in
theorem fiberEntropy_bounds (p : ι → ℝ) (f : ι → κ) (hp : ∀ i, 0 ≤ p i)
    (M : ℕ) (hM : 0 < M) (hc : ∀ j, (fiberFinset f j).card ≤ M) (j : κ) :
    0 ≤ fiberEntropy p f j ∧ fiberEntropy p f j ≤ Real.log M := by
  have hq := marginalMass_nonneg p f hp j
  rcases eq_or_lt_of_le hq with he | hq'
  · have hz : fiberEntropy p f j = 0 := by simp [fiberEntropy, ← he]
    rw [hz]
    exact ⟨le_rfl, Real.log_nonneg (by exact_mod_cast hM)⟩
  · let S := fiberFinset f j
    let q := marginalMass p f j
    have hweights : ∑ i ∈ S, (p i / q) = 1 := by
      rw [← sum_div, show ∑ i ∈ S, p i = q from rfl, div_self hq'.ne']
    have hp' (i : ι) (_ : i ∈ S) : 0 ≤ p i / q := div_nonneg (hp i) hq
    have hSn : S.Nonempty := by
      by_contra! he
      simp [he] at hweights
    exact ⟨negMulLog_sum_nonneg S _ hp' hweights,
      (negMulLog_sum_le_log_card S _ hp' hweights).trans
        (Real.log_le_log (by exact_mod_cast card_pos.mpr hSn) (by exact_mod_cast hc j))⟩

/-- Entropy lost by forgetting the child label is the weighted entropy of the
    normalized fine distributions in the coarse fibers. -/
theorem shannon_chain_rule (p : ι → ℝ) (f : ι → κ) (hp : ∀ i, 0 ≤ p i) :
    shannon p = shannon (marginalMass p f) +
      ∑ j, marginalMass p f j * fiberEntropy p f j := by
  have hlocal (j : κ) :
      ∑ i ∈ fiberFinset f j, Real.negMulLog (p i) =
        Real.negMulLog (marginalMass p f j) + marginalMass p f j * fiberEntropy p f j := by
    let S := fiberFinset f j
    let q := marginalMass p f j
    have hq := marginalMass_nonneg p f hp j
    change 0 ≤ q at hq
    rcases eq_or_lt_of_le hq with he | hq'
    · have hpz (i : ι) (hi : i ∈ S) : p i = 0 :=
        le_antisymm ((single_le_sum (fun i _ => hp i) hi).trans_eq he.symm) (hp i)
      change (∑ i ∈ S, Real.negMulLog (p i)) = Real.negMulLog q + q * fiberEntropy p f j
      rw [← he]
      simp only [Real.negMulLog_zero, zero_mul, add_zero]
      exact sum_eq_zero fun i hi => by rw [hpz i hi, Real.negMulLog_zero]
    · have hweights : ∑ i ∈ S, (p i / q) = 1 := by
        rw [← sum_div, show ∑ i ∈ S, p i = q from rfl, div_self hq'.ne']
      change (∑ i ∈ S, Real.negMulLog (p i)) =
        Real.negMulLog q + q * ∑ i ∈ S, Real.negMulLog (p i / q)
      calc
        _ = ∑ i ∈ S, Real.negMulLog (q * (p i / q)) := sum_congr rfl fun i _ => by
          rw [mul_div_cancel₀ _ hq'.ne']
        _ = _ := by
          simp only [Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hweights, one_mul]
  calc
    shannon p = ∑ j, ∑ i ∈ fiberFinset f j, Real.negMulLog (p i) :=
      (sum_fiberwise univ f _).symm
    _ = _ := by simp only [hlocal, sum_add_distrib, shannon]

theorem shannonBits_branch_bound (p : ι → ℝ) (f : ι → κ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (M : ℕ) (hM : 0 < M) (hc : ∀ j, (fiberFinset f j).card ≤ M) :
    0 ≤ shannonBits p - shannonBits (marginalMass p f) ∧
      shannonBits p - shannonBits (marginalMass p f) ≤ Real.logb 2 M := by
  have hq j := marginalMass_nonneg p f hp j
  have hb j := fiberEntropy_bounds p f hp M hM hc j
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : shannonBits p - shannonBits (marginalMass p f) =
      (∑ j, marginalMass p f j * fiberEntropy p f j) / Real.log 2 := by
    unfold shannonBits
    rw [← sub_div, shannon_chain_rule p f hp, add_sub_cancel_left]
  rw [heq]
  refine ⟨div_nonneg (sum_nonneg (fun j _ => mul_nonneg (hq j) (hb j).1)) hl.le,
    div_le_div_of_nonneg_right ?_ hl.le⟩
  calc
    _ ≤ ∑ j, marginalMass p f j * Real.log M :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j).2 (hq j)
    _ = _ := by rw [← sum_mul, marginalMass_sum, hs, one_mul]

end Marginal

#print axioms Network.shannon_chain_rule
#print axioms Network.shannonBits_branch_bound

end Network
