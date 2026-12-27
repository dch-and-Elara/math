import Ising.Model
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Ising

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def maskConfigEquiv : Finset V ≃ Config V where
  toFun U x := decide (x ∈ U)
  invFun s := univ.filter (fun x ↦ s x = true)
  left_inv U := by ext x; simp
  right_inv s := by funext x; cases h : s x <;> simp [h]

lemma sum_mask_products (f : V → Bool → ℝ) :
    (∑ U : Finset V, ∏ i, f i (decide (i ∈ U))) = ∏ i, (f i false + f i true) := by
  rw [Fintype.sum_equiv (maskConfigEquiv (V := V)) _ (fun s ↦ ∏ i, f i (s i)) (by intro; rfl)]
  rw [← Fintype.prod_sum]
  simp [add_comm]

noncomputable def bernWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def bernoulliMask (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : Law (Finset V) where
  mass U := ∏ i, bernWeight p (decide (i ∈ U))
  nonneg U := prod_nonneg fun i _ ↦ by
    by_cases h : i ∈ U <;> simp [bernWeight, h, hp, sub_nonneg.mpr h1]
  total := by
    rw [sum_mask_products]
    simp [bernWeight]

lemma bernoulli_product_mean (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (f : V → Bool → ℝ) :
    (bernoulliMask p hp h1).mean (fun U ↦ ∏ i, f i (decide (i ∈ U))) =
      ∏ i, ((1 - p) * f i false + p * f i true) := by
  unfold Law.mean bernoulliMask
  simp_rw [← prod_mul_distrib]
  rw [sum_mask_products (fun i b ↦ bernWeight p b * f i b)]
  simp [bernWeight]

lemma prod_one_site (x : V) (f : Bool → ℝ) (s : Config V) :
    (∏ i, if i = x then f (s i) else 1) = f (s x) := by
  rw [prod_eq_single x]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma bernoulli_site_mean (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (x : V) (f : Bool → ℝ) :
    (bernoulliMask p hp h1).mean (fun U ↦ f (decide (x ∈ U))) =
      (1 - p) * f false + p * f true := by
  let g (i : V) (b : Bool) := if i = x then f b else 1
  have hsite (U : Finset V) : f (decide (x ∈ U)) = ∏ i, g i (decide (i ∈ U)) :=
    (prod_one_site x f (maskConfigEquiv U)).symm
  simp_rw [hsite]
  rw [bernoulli_product_mean p hp h1 g]
  rw [prod_eq_single x]
  · simp [g]
  · intro i _ hi; simp [g, hi]
  · simp

noncomputable def bernResidual (p : ℝ) (b : Bool) : ℝ := if b then p⁻¹ - 1 else -1

lemma bernResidual_mean (p : ℝ) (hp : 0 < p) :
    (1 - p) * bernResidual p false + p * bernResidual p true = 0 := by
  simp only [bernResidual, Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ring

lemma bernResidual_second (p : ℝ) (hp : 0 < p) :
    (1 - p) * (bernResidual p false)^2 + p * (bernResidual p true)^2 = (1 - p) / p := by
  simp only [bernResidual, Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ring

lemma bernResidual_cross (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (x y : V) (hxy : x ≠ y) :
    (bernoulliMask p hp.le h1).mean (fun U ↦
      bernResidual p (decide (x ∈ U)) * bernResidual p (decide (y ∈ U))) = 0 := by
  let f (i : V) (b : Bool) := if i = x then bernResidual p b else 1
  let g (i : V) (b : Bool) := if i = y then bernResidual p b else 1
  have hprod (U : Finset V) :
      bernResidual p (decide (x ∈ U)) * bernResidual p (decide (y ∈ U)) =
        ∏ i, f i (decide (i ∈ U)) * g i (decide (i ∈ U)) := by
    rw [prod_mul_distrib]
    congr 1
    · exact (prod_one_site x _ (maskConfigEquiv U)).symm
    · exact (prod_one_site y _ (maskConfigEquiv U)).symm
  simp_rw [hprod]
  rw [bernoulli_product_mean p hp.le h1 (fun i b ↦ f i b * g i b)]
  apply prod_eq_zero (mem_univ x)
  simpa [f, g, hxy] using bernResidual_mean p hp

noncomputable def thinEstimate (p : ℝ) (a : V → ℝ) (U : Finset V) (s : Config V) : ℝ :=
  ∑ i, if i ∈ U then p⁻¹ * a i * spin (s i) else 0

theorem bernoulli_mse (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (a : V → ℝ) (s : Config V) :
    (bernoulliMask p hp.le h1).mean (fun U ↦
      (thinEstimate p a U s - ∑ i, a i * spin (s i))^2) =
      ((1 - p) / p) * ∑ i, (a i)^2 := by
  let e (i : V) (U : Finset V) := bernResidual p (decide (i ∈ U))
  let b (i : V) := a i * spin (s i)
  have herror (U : Finset V) :
      thinEstimate p a U s - ∑ i, a i * spin (s i) = ∑ i, e i U * b i := by
    rw [thinEstimate, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ U <;> simp [e, b, bernResidual, h] <;> ring
  let q : Law (Finset V) := bernoulliMask p hp.le h1
  change q.mean _ = _
  simp_rw [herror, pow_two]
  have hcross (i j : V) :
      q.mean (fun U ↦ e i U * e j U) = if i = j then (1-p)/p else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ite_eq_left rfl]
      change (bernoulliMask p hp.le h1).mean (fun U ↦
        bernResidual p (decide (i ∈ U)) * bernResidual p (decide (i ∈ U))) = _
      simp_rw [← pow_two]
      rw [bernoulli_site_mean p hp.le h1 i (fun z ↦ (bernResidual p z)^2)]
      exact bernResidual_second p hp
    · simpa [e, q, hij] using bernResidual_cross p hp h1 i j hij
  calc
    _ = ∑ i, ∑ j, (b i * b j) * q.mean (fun U ↦ e i U * e j U) := by
      unfold Law.mean
      simp_rw [mul_sum, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro U _
      ring
    _ = _ := by
      simp_rw [hcross]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · simp only [ite_true, b, ← pow_two, mul_pow, spin_sq, mul_one, mul_comm]
      · intro j _ hij; simp [Ne.symm hij]
      · simp

end Ising
