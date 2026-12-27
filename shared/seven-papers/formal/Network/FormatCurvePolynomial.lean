import Network.FormatCurve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.Polynomial

namespace Network

open Set Filter Polynomial Finset
open scoped _root_.Topology BigOperators

/-- Each polynomial coefficient is dominated by any strictly decaying
    real exponential. -/
theorem format_polynomial_exp_decay (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => p.eval t * Real.exp (-b * t)) atTop (𝓝 0) := by
  have hp (k : ℕ) :
      Tendsto (fun t : ℝ => p.coeff k * (t ^ k * Real.exp (-b*t))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb).const_mul (p.coeff k)
    simpa only [Real.rpow_natCast, mul_zero] using h
  have h : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range (p.natDegree+1),
      p.coeff k * (t^k * Real.exp (-b*t))) atTop (𝓝 (∑ k ∈ Finset.range (p.natDegree+1), 0)) :=
    tendsto_finsetSum _ fun k _ => hp k
  simpa only [Finset.sum_const_zero, ← mul_assoc, ← Finset.sum_mul,
    ← Polynomial.eval_eq_sum_range] using h

/-- In a finite nonempty list of distinct exponentials with nonzero polynomial
    coefficients, the maximal exponent proves the sum is nonzero as a function. -/
theorem format_exp_polynomial_nonzero {I : Type*} (A : Finset I) (hne : A.Nonempty)
    (p : I → ℝ[X]) (a : I → ℝ) (hp : ∀ i ∈ A, p i ≠ 0)
    (ha : Set.InjOn a A) :
    ∃ t : ℝ, ∑ i ∈ A, (p i).eval t * Real.exp (a i * t) ≠ 0 := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image A a hne
  by_contra! hzero
  have hvan (i : I) (hi : i ∈ A.erase j) :
      Tendsto (fun t : ℝ => (p i).eval t * Real.exp ((a i - a j)*t)) atTop (𝓝 0) := by
    have hiA := (mem_erase.mp hi).2
    have hlt : a i < a j :=
      lt_of_le_of_ne (hmax i hiA) (fun he => (mem_erase.mp hi).1 (ha hiA hj he))
    simpa only [neg_sub] using format_polynomial_exp_decay (p i) (sub_pos.mpr hlt)
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ A.erase j,
      (p i).eval t * Real.exp ((a i-a j)*t)) atTop (𝓝 (∑ i ∈ A.erase j, 0)) :=
    tendsto_finsetSum _ hvan
  have hnorm (t : ℝ) : (p j).eval t =
      -(∑ i ∈ A.erase j, (p i).eval t * Real.exp ((a i-a j)*t)) := by
    have he (i : I) :
        (p i).eval t * Real.exp ((a i - a j)*t) =
        ((p i).eval t * Real.exp (a i*t)) * Real.exp (-(a j*t)) := by
      rw [show (a i-a j)*t = a i*t + -(a j*t) by ring, Real.exp_add, mul_assoc]
    have hz : ∑ i ∈ A, (p i).eval t * Real.exp ((a i-a j)*t) = 0 := by
      simp_rw [he, ← Finset.sum_mul, hzero t, zero_mul]
    rw [← Finset.sum_erase_add A _ hj] at hz
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one] at hz
    linarith
  have ht : Tendsto (p j).eval atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, neg_zero] using hsum.neg.congr (fun t => (hnorm t).symm)
  by_cases hd : (p j).natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero hd
    rw [he] at ht
    have ht' : Tendsto (fun _ : ℝ => (p j).coeff 0) atTop (𝓝 0) := by simpa using ht
    have hz := tendsto_nhds_unique ht' tendsto_const_nhds
    apply hp j hj
    rw [he, ← hz, Polynomial.C_0]
  · have hdeg : 0 < (p j).degree := by
      exact (Polynomial.natDegree_pos_iff_degree_pos).mp (Nat.pos_of_ne_zero hd)
    have he : Tendsto (fun t => |(p j).eval t|) atTop (𝓝 0) := by simpa using ht.abs
    have hi : Tendsto (fun t => |(p j).eval t|) atTop atTop := Polynomial.abs_tendsto_atTop hdeg
    obtain ⟨t,hl,hu⟩ := ((hi.eventually (eventually_gt_atTop (1:ℝ))).and
      (he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
    exact lt_asymm hl hu

#print axioms Network.format_exp_polynomial_nonzero

end Network
