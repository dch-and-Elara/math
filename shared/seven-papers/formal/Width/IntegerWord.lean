import Width.LocalReturn
import Width.Labels
import Width.Arithmetic

open scoped Matrix BigOperators

namespace Width

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem matrixWord_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (A : ℕ → Matrix I I R) (n : ℕ) :
    (matrixWord A n).map f = matrixWord (fun j => (A j).map f) n := by
  induction n with
  | zero => simp [matrixWord, Matrix.map_one]
  | succ n ih => rw [matrixWord, matrixWord, Matrix.map_mul, ih]

theorem matrixWord_normalized {q : ℕ} (τ : ℝ) (g : ℕ → GapLabel q I) (n : ℕ) :
    matrixWord (fun j => (g j).normalized τ) n =
      (τ^(∑ j ∈ Finset.range n, (g j).length))⁻¹ •
        (matrixWord (fun j => (g j).entries) n).map (Nat.castRingHom ℝ) := by
  induction n with
  | zero => simp [matrixWord, Matrix.map_one]
  | succ n ih =>
    rw [matrixWord, matrixWord, ih, Matrix.map_mul, Finset.sum_range_succ, pow_add, mul_inv]
    have h (j : ℕ) : (g j).normalized τ =
        (τ^(g j).length)⁻¹ • (g j).entries.map (Nat.castRingHom ℝ) := by
      ext i k
      simp [GapLabel.normalized, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem nonnegative_mulVec (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ (A *ᵥ x) i :=
  fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hx j))

/-- No nonempty normalized integer word has a nonzero fixed vector, if
    every normalized letter contracts the same cone gauge. -/
theorem no_normalized_word_fixed_vector {q : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hc : ConjugateAbove τ) (G : ConeGauge I)
    (g : ℕ → GapLabel q I)
    (hcontract : ∀ j x, (∀ i, 0 ≤ x i) → G.V ((g j).normalized τ *ᵥ x) ≤ G.V x)
    (n : ℕ) (hn : 0 < n) (v : I → ℝ) (hv : v ≠ 0) :
    matrixWord (fun j => (g j).normalized τ) n *ᵥ v ≠ v := by
  intro he
  let m := ∑ j ∈ Finset.range n, (g j).length
  have hm : 0 < m := (g 0).positive.trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (g j).length) (Finset.mem_range.mpr hn))
  let P : Matrix I I ℤ := (matrixWord (fun j => (g j).entries) n).map (Nat.castRingHom ℤ)
  have hP : ∀ i j, 0 ≤ P i j := fun i j => Nat.cast_nonneg _
  have hnorm : matrixWord (fun j => (g j).normalized τ) n =
      (τ^m)⁻¹ • P.map (Int.castRingHom ℝ) := by
    rw [matrixWord_normalized]
    congr 1
  have hscale (x : I → ℝ) :
      P.map (Int.castRingHom ℝ) *ᵥ x =
        τ^m • (matrixWord (fun j => (g j).normalized τ) n *ᵥ x) := by
    rw [hnorm, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (pow_pos hτ _).ne', one_smul]
  have hnon : ∀ j i k, 0 ≤ (g j).normalized τ i k :=
    fun j i k => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hτ.le _)
  have hiter (k : ℕ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
      G.V (matrixWord (fun j => (g j).normalized τ) k *ᵥ x) ≤ G.V x := by
    induction k with
    | zero => simp [matrixWord]
    | succ k ih =>
      rw [matrixWord, ← Matrix.mulVec_mulVec]
      exact (hcontract k _ (nonnegative_mulVec _ (matrixWord_nonneg _ hnon k) x hx)).trans ih
  refine no_attaining_integer_product hτ hc P hP m hm G.V G.pos G.mono G.hom (fun x hx => ?_) v hv ?_
  · rw [hscale, G.hom _ _ (pow_nonneg hτ.le _) (nonnegative_mulVec _ (matrixWord_nonneg _ hnon n) x hx)]
    exact mul_le_mul_of_nonneg_left (hiter n x hx) (pow_nonneg hτ.le _)
  · rw [hscale, he]

end Width


