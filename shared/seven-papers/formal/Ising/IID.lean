import Ising.Moments
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Ising.Law

open Finset
open scoped BigOperators

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

noncomputable def iid (μ : Law Ω) (I : Type*) [Fintype I] [DecidableEq I] : Law (I → Ω) where
  mass u := ∏ i, μ.mass (u i)
  nonneg u := prod_nonneg fun i _ ↦ μ.nonneg (u i)
  total := by rw [← Fintype.prod_sum]; simp [μ.total]

lemma iid_mean_product (μ : Law Ω) (F : I → Ω → ℝ) :
    (μ.iid I).mean (fun u ↦ ∏ i, F i (u i)) = ∏ i, μ.mean (F i) := by
  unfold mean iid
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum fun i x ↦ μ.mass x * F i x).symm

private lemma one_coord_product (f : Ω → ℝ) (i : I) (u : I → Ω) :
    (∏ j, if j = i then f (u j) else 1) = f (u i) := by
  rw [prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma iid_mean_coord (μ : Law Ω) (f : Ω → ℝ) (i : I) :
    (μ.iid I).mean (fun u ↦ f (u i)) = μ.mean f := by
  rw [show (fun u : I → Ω ↦ f (u i)) =
    (fun u ↦ ∏ j, (fun j x ↦ if j = i then f x else 1) j (u j)) from
    funext fun u ↦ (one_coord_product f i u).symm]
  rw [iid_mean_product μ (fun j x ↦ if j = i then f x else 1), prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj, μ.mean_const]
  · simp

lemma iid_centered_cross (μ : Law Ω) (f : Ω → ℝ) (hf : μ.mean f = 0) {i j : I} (hij : i ≠ j) :
    (μ.iid I).mean (fun u ↦ f (u i) * f (u j)) = 0 := by
  let F (k : I) (x : Ω) := if k = i then f x else 1
  let G (k : I) (x : Ω) := if k = j then f x else 1
  have he (u : I → Ω) : f (u i) * f (u j) = ∏ k, F k (u k) * G k (u k) := by
    rw [prod_mul_distrib]
    congr 1
    · exact (one_coord_product f i u).symm
    · exact (one_coord_product f j u).symm
  simp_rw [he]
  rw [iid_mean_product μ (fun k x ↦ F k x * G k x)]
  exact prod_eq_zero (mem_univ i) (by simp [F, G, hij, hf])

lemma iid_sum_centered_sq (μ : Law Ω) (f : Ω → ℝ) (hf : μ.mean f = 0) :
    (μ.iid I).mean (fun u ↦ (∑ i, f (u i))^2) = Fintype.card I * μ.mean (fun x ↦ (f x)^2) := by
  simp only [pow_two, sum_mul, mul_sum]
  simp_rw [mean_sum]
  calc
    _ = ∑ i : I, μ.mean (fun x ↦ f x * f x) := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · exact iid_mean_coord μ (fun x ↦ f x * f x) i
      · intro j _ hj
        exact μ.iid_centered_cross f hf hj
      · simp
    _ = _ := by simp [sum_const, nsmul_eq_mul]

end Ising.Law
