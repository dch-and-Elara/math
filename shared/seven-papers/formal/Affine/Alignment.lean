import Affine.Cube
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem flip_twice (x : Cube ι) (i : ι) : x + axis i + axis i = x := by
  funext j
  simp [Pi.add_apply, add_assoc]

def flip (i : ι) : Equiv.Perm (Cube ι) :=
  { toFun := fun x => x + axis i
    invFun := fun x => x + axis i
    left_inv := fun x => flip_twice x i
    right_inv := fun x => flip_twice x i }

noncomputable def corr (f : Cube ι → ℝ) (c : Cube ι → Bit) : ℝ :=
  ∑ x, f x * sign (c x)

noncomputable def levelOne (f : Cube ι → ℝ) : ℝ :=
  ∑ i, (corr f (fun x => x i)) ^ 2

def Align (f : Cube ι → ℝ) (c : Cube ι → Bit) (i : ι) : Prop :=
  ∀ x, f x ≠ f (x + axis i) → c x = x i

def Allowed (A : Matrix ι ι Bit) (j i : ι) : Prop :=
  ∃ e : Equiv.Perm ι, (∀ k, A k (e k) = 1) ∧ e j = i

theorem corr_double (f : Cube ι → ℝ) (c : Cube ι → Bit) (i : ι)
    (hc : ∀ x, c (x + axis i) = c x + 1) :
    2 * corr f c = ∑ x, (f x - f (x + axis i)) * sign (c x) := by
  have h := Equiv.sum_comp (flip i) (fun x => f x * sign (c x))
  change (∑ x, f (x + axis i) * sign (c (x + axis i))) = corr f c at h
  simp only [hc, sign_flip, mul_neg, sum_neg_distrib] at h
  simp only [sub_mul, sum_sub_distrib]
  unfold corr at *
  linarith

theorem native_edge (f : Cube ι → ℝ) (hf : IsIncreasing f) (i : ι) (x : Cube ι) :
    (f x - f (x + axis i)) * sign (x i) = |f x - f (x + axis i)| := by
  rcases bit_cases (x i) with h | h
  · rw [h, sign_zero, abs_of_nonpos (sub_nonpos.mpr (hf x i h))]
    ring
  · have hu : (x + axis i) i = 0 := by
      simp [h, show (1 : Bit) + 1 = 0 by decide]
    have hv := hf (x + axis i) i hu
    rw [flip_twice] at hv
    rw [h, sign_one, mul_one, abs_of_nonneg (sub_nonneg.mpr hv)]

theorem corr_native_nonneg (f : Cube ι → ℝ) (hf : IsIncreasing f) (i : ι) :
    0 ≤ corr f (fun x => x i) := by
  have h := corr_double f (fun x => x i) i (by simp)
  simp only [native_edge f hf] at h
  have hn : 0 ≤ ∑ x, |f x - f (x + axis i)| := sum_nonneg fun x _ => abs_nonneg _
  linarith

theorem corr_le_native (f : Cube ι → ℝ) (hf : IsIncreasing f)
    (c : Cube ι → Bit) (i : ι) (hc : ∀ x, c (x + axis i) = c x + 1) :
    corr f c ≤ corr f (fun x => x i) := by
  have h := corr_double f c i hc
  have hn := corr_double f (fun x => x i) i (by simp)
  simp only [native_edge f hf] at hn
  have hs : ∑ x, (f x - f (x + axis i)) * sign (c x) ≤
      ∑ x, |f x - f (x + axis i)| := by
    apply sum_le_sum
    intro x _
    rcases bit_cases (c x) with z | z
    · simpa [z, mul_neg_one] using neg_le_abs (f x - f (x + axis i))
    · simpa [z] using le_abs_self (f x - f (x + axis i))
  linarith

theorem align_of_corr_eq (f : Cube ι → ℝ) (hf : IsIncreasing f)
    (c : Cube ι → Bit) (i : ι) (hc : ∀ x, c (x + axis i) = c x + 1)
    (heq : corr f c = corr f (fun x => x i)) : Align f c i := by
  have h := corr_double f c i hc
  have hn := corr_double f (fun x => x i) i (by simp)
  simp only [native_edge f hf] at hn
  have hs : ∑ x, (|f x - f (x + axis i)| -
      (f x - f (x + axis i)) * sign (c x)) = 0 := by
    rw [sum_sub_distrib, ← hn, ← h, heq, sub_self]
  have hp := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ univ) => sub_nonneg.mpr
    (show (f x - f (x + axis i)) * sign (c x) ≤ |f x - f (x + axis i)| by
      rcases bit_cases (c x) with z | z
      · simpa [z, mul_neg_one] using neg_le_abs (f x - f (x + axis i))
      · simpa [z] using le_abs_self (f x - f (x + axis i))))).mp hs
  intro x hx
  have hh := hp x (mem_univ x)
  rw [← native_edge f hf i x, sub_eq_zero, mul_right_inj' (sub_ne_zero.mpr hx)] at hh
  rcases bit_cases (x i) with u | u <;> rcases bit_cases (c x) with v | v <;>
    simp_all <;> linarith

theorem obs_flips (A : Matrix ι ι Bit) (b : Cube ι) {j i : ι} (h : A j i = 1)
    (x : Cube ι) : affine A b (x + axis i) j = affine A b x j + 1 := by
  rw [affine_add]
  simp [h]

theorem corr_observed (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (j : ι) :
    corr (g ∘ affine A b) (fun x => affine A b x j) = corr g (fun x => x j) :=
  Equiv.sum_comp (affineEquiv A b hA) (fun x => g x * sign (x j))

theorem observed_abs_le (A : Matrix ι ι Bit) (b : Cube ι) {j i : ι}
    (h : A j i = 1) (f : Cube ι → ℝ) (hf : IsIncreasing f) :
    |corr f (fun x => affine A b x j)| ≤ corr f (fun x => x i) := by
  let c : Cube ι → Bit := fun x => affine A b x j
  have hflip := obs_flips A b h
  have hp := corr_le_native f hf c i hflip
  have hm := corr_le_native f hf (fun x => c x + 1) i (by
    intro x
    change affine A b (x + axis i) j + 1 = _
    rw [hflip x])
  have hn : corr f (fun x => c x + 1) = - corr f c := by
    simp [corr, mul_neg, sum_neg_distrib]
  rw [hn] at hm
  exact abs_le.mpr ⟨by linarith, hp⟩

theorem levelOne_comparison (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b)) :
    levelOne g ≤ levelOne (g ∘ affine A b) := by
  obtain ⟨e, he⟩ := support_matching A hA
  unfold levelOne
  rw [← Equiv.sum_comp e (fun i => (corr (g ∘ affine A b) (fun x => x i)) ^ 2)]
  apply sum_le_sum
  intro j _
  have h := observed_abs_le A b (he j) (g ∘ affine A b) hf
  rw [corr_observed A b hA g j] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

theorem align_allowed_of_levelOne_eq (A : Matrix ι ι Bit) (b : Cube ι)
    (hA : A.det ≠ 0) (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b))
    (hg : ∀ i, 0 ≤ corr g (fun x => x i)) (heq : levelOne g = levelOne (g ∘ affine A b))
    {j i : ι} (hji : Allowed A j i) :
    Align (g ∘ affine A b) (fun x => affine A b x j) i := by
  obtain ⟨e, he, rfl⟩ := hji
  let f := g ∘ affine A b
  have hle (k : ι) : corr g (fun x => x k) ≤ corr f (fun x => x (e k)) := by
    rw [← corr_observed A b hA g k]
    exact corr_le_native f hf _ _ (obs_flips A b (he k))
  have hn := hg
  have hp (k : ι) : 0 ≤ (corr f (fun x => x (e k))) ^ 2 - (corr g (fun x => x k)) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hn k) (hle k) 2)
  have hs : ∑ k, ((corr f (fun x => x (e k))) ^ 2 - (corr g (fun x => x k)) ^ 2) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp e (fun k => (corr f (fun x => x k)) ^ 2)]
    exact sub_eq_zero.mpr heq.symm
  have hz := (sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ univ) => hp k)).mp hs j (mem_univ j)
  have hcorr : corr g (fun x => x j) = corr f (fun x => x (e j)) := by
    nlinarith [hn j, hle j, mul_nonneg (hn j)
      (sub_nonneg.mpr (hle j)), sq_nonneg (corr f (fun x => x (e j)) - corr g (fun x => x j))]
  apply align_of_corr_eq f hf _ _ (obs_flips A b (he j))
  rw [corr_observed A b hA g j, hcorr]

#print axioms levelOne_comparison

end Affine


