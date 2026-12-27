import Network.SlidingEntropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace Network

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- Conditional self-information in nats. Zero mass symbols are treated separately
    when constructing the typical set. -/
noncomputable def childProb (p : A → ℝ) (f : A → B) (x : A) : ℝ :=
  p x / marginalMass p f (f x)

noncomputable def childInfo (p : A → ℝ) (f : A → B) (x : A) : ℝ :=
  -Real.log (childProb p f x)

omit [Fintype B] in
theorem childProb_bounds (p : A → ℝ) (f : A → B) (hp : ∀ x, 0 ≤ p x) (x : A) :
    0 ≤ childProb p f x ∧ childProb p f x ≤ 1 := by
  have h := marginalMass_nonneg p f hp (f x)
  refine ⟨div_nonneg (hp x) h, ?_⟩
  unfold childProb
  rcases h.eq_or_lt with he | hpos
  · simp [← he]
  · apply (div_le_one hpos).mpr
    exact single_le_sum (fun i _ => hp i) ((mem_fiberFinset f _ _).mpr rfl)

omit [Fintype B] in
theorem childProb_mass (p : A → ℝ) (f : A → B) (hp : ∀ x, 0 ≤ p x) (x : A) :
    marginalMass p f (f x) * childProb p f x = p x := by
  by_cases h : p x = 0
  · simp [childProb,h]
  have hpos : 0 < marginalMass p f (f x) :=
    ((hp x).lt_of_ne (Ne.symm h)).trans_le
      (single_le_sum (fun i _ => hp i) ((mem_fiberFinset f _ _).mpr rfl))
  exact mul_div_cancel₀ _ hpos.ne'

theorem childInfo_mean (p : A → ℝ) (f : A → B) (hp : ∀ x, 0 ≤ p x) :
    ∑ x, p x * childInfo p f x = shannon p - shannon (marginalMass p f) := by
  rw [shannon_chain_rule p f hp, add_sub_cancel_left, ← sum_fiberwise univ f]
  apply sum_congr rfl
  intro j _
  rw [fiberEntropy, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hij := (mem_fiberFinset f j i).mp hi
  rw [← hij, Real.negMulLog_eq_neg]
  change p i * -Real.log (childProb p f i) =
    marginalMass p f (f i) * -(childProb p f i * Real.log (childProb p f i))
  rw [mul_neg, mul_neg, ← mul_assoc, childProb_mass p f hp]

theorem prob_log_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x * (-Real.log x)^2 ≤ 4 := by
  have h := Real.negMulLog_le_one_sub_self (Real.sqrt_nonneg x)
  simp only [Real.negMulLog_eq_neg, Real.log_sqrt hx] at h
  have hn : 0 ≤ Real.sqrt x * (-Real.log x) :=
    mul_nonneg (Real.sqrt_nonneg x) (neg_nonneg.mpr (Real.log_nonpos hx hx'))
  have hl : Real.sqrt x * (-Real.log x) ≤ 2 := by linarith [Real.sqrt_nonneg x]
  have hsq := pow_le_pow_left₀ hn hl 2
  rw [mul_pow, Real.sq_sqrt hx] at hsq
  norm_num at hsq
  simpa using hsq

theorem childInfo_second (p : A → ℝ) (f : A → B) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {M : ℕ} (hc : ∀ j, (fiberFinset f j).card ≤ M) :
    ∑ x, p x * (childInfo p f x)^2 ≤ 4 * M := by
  rw [← sum_fiberwise univ f]
  calc
    _ ≤ ∑ j, marginalMass p f j * (4 * M) := by
      apply sum_le_sum
      intro j _
      calc
        _ ≤ ∑ _i ∈ fiberFinset f j, marginalMass p f j * 4 := by
          apply sum_le_sum
          intro i hi
          rw [← (mem_fiberFinset f j i).mp hi]
          have h := childProb_bounds p f hp i
          have hle := mul_le_mul_of_nonneg_left (prob_log_sq h.1 h.2)
            (marginalMass_nonneg p f hp (f i))
          rw [← mul_assoc, childProb_mass p f hp] at hle
          exact hle
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hc j) (by norm_num))
            (marginalMass_nonneg p f hp j)
    _ = _ := by rw [← sum_mul, marginalMass_sum, hs, one_mul]

noncomputable def wordMass {d : ℕ} (p : A → ℝ) (x : Fin d → A) : ℝ :=
  ∏ k, p (x k)

theorem wordMass_sum (p : A → ℝ) (hs : ∑ a, p a = 1) (d : ℕ) :
    ∑ x : Fin d → A, wordMass p x = 1 := by
  simpa only [wordMass, hs, prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin d) a => p a)).symm

omit [Fintype A] in
theorem wordMass_nonneg (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) {d : ℕ} (x : Fin d → A) :
    0 ≤ wordMass p x := prod_nonneg fun _ _ => hp _

/-- Spatial product moment identity. It also applies to a different finite
    alphabet and distribution at each choice of depth. -/
theorem word_variance (p g : A → ℝ) (hs : ∑ a, p a = 1) (hg : ∑ a, p a * g a = 0)
    (d : ℕ) :
    ∑ x : Fin d → A, wordMass p x * (∑ k, g (x k))^2 =
      d * ∑ a, p a * (g a)^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let W (x : Fin d → A) := ∑ k, g (x k)
    let V := ∑ a, p a * (g a)^2
    have step (x : Fin d → A) :
        ∑ a, p a * wordMass p x * (g a + W x)^2 =
          wordMass p x * V + wordMass p x * (W x)^2 := by
      calc
        _ = ∑ a, (wordMass p x * (p a * (g a)^2) +
            2 * wordMass p x * W x * (p a * g a) + wordMass p x * (W x)^2 * p a) :=
          sum_congr rfl fun _ _ => by ring
        _ = _ := by simp only [sum_add_distrib, ← mul_sum, hg, hs, mul_zero, add_zero, mul_one, V]
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => A)).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.consEquiv_apply, wordMass, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    change (∑ x : Fin d → A, ∑ a, p a * wordMass p x * (g a + W x)^2) = _
    simp_rw [step]
    rw [sum_add_distrib, ← sum_mul, wordMass_sum p hs, one_mul]
    unfold W V
    rw [ih, Nat.cast_succ]
    ring

theorem centered_second_bound (p g : A → ℝ) (hs : ∑ a, p a = 1) {u : ℝ}
    (hg : ∑ a, p a * g a = u) :
    ∑ a, p a * (g a - u)^2 ≤ ∑ a, p a * (g a)^2 := by
  calc
    _ = ∑ a, (p a * (g a)^2 - 2 * u * (p a * g a) + u^2 * p a) :=
      sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hg, hs]
      nlinarith [sq_nonneg u]

def TypicalChild {d : ℕ} (p : A → ℝ) (f : A → B) (r : ℝ) (x : Fin d → A) : Prop :=
  0 < wordMass p x ∧ (∑ k, childInfo p f (x k)) ≤ d * r

/-- Chebyshev's bound for either tail, with no inverse minimum probability.
    Only the maximal number of children enters the constant. -/
theorem childInfo_tail (p : A → ℝ) (f : A → B) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {M : ℕ} (hc : ∀ j, (fiberFinset f j).card ≤ M)
    {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) {u : ℝ}
    (hu : shannon p - shannon (marginalMass p f) = u)
    (bad : Finset (Fin d → A))
    (hbad : ∀ x ∈ bad, 0 < wordMass p x →
      d * δ ≤ |(∑ k, childInfo p f (x k)) - d * u|) :
    ∑ x ∈ bad, wordMass p x ≤ 4 * M / (d * δ^2) := by
  let g (a : A) := childInfo p f a - u
  have hmean := (childInfo_mean p f hp).trans hu
  have hg : ∑ a, p a * g a = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hs, hmean, one_mul, sub_self]
  have hm := (centered_second_bound p _ hs hmean).trans (childInfo_second p f hp hs hc)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : (∑ x ∈ bad, wordMass p x) * (d * δ)^2 ≤ d * (4 * M : ℝ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x ∈ bad, wordMass p x * (∑ k, g (x k))^2 := by
        apply sum_le_sum
        intro x hx
        rcases (wordMass_nonneg p hp x).eq_or_lt with hz | hz
        · simp [← hz]
        apply mul_le_mul_of_nonneg_left _ hz.le
        have h := pow_le_pow_left₀ (mul_pos hd' hδ).le (hbad x hx hz) 2
        rw [sq_abs] at h
        simpa only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul] using h
      _ ≤ ∑ x : Fin d → A, wordMass p x * (∑ k, g (x k))^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg (wordMass_nonneg p hp x) (sq_nonneg _)
      _ ≤ _ := by rw [word_variance p g hs hg]; exact mul_le_mul_of_nonneg_left hm hd'.le
  apply (le_div_iff₀ (by positivity : 0 < (d : ℝ) * δ^2)).mpr
  apply le_of_mul_le_mul_left _ hd'
  convert hle using 1
  ring

#print axioms Network.childInfo_tail
#print axioms Network.childInfo_mean
#print axioms Network.childInfo_second
#print axioms Network.word_variance

end Network
