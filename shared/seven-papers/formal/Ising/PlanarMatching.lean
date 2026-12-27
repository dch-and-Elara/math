import Ising.PlanarApplications

namespace Ising

open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- The witness is a set of k distinct sites. It works for an arbitrary
finite field once the corresponding variance lower bound is known. -/
theorem square_clue_lower_of_variance (n : ℕ) (hn : 2 ≤ n) (g : SquareBox n → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hvar : c*(n:ℝ)^(15/4:ℝ) ≤ variance (gibbs (criticalSquare n) g ∅ (fun _ ↦ false)) totalSpin)
    (k : ℕ) (hk : 0 < k) (hkN : k ≤ n^2) :
    ∃ U : Finset (SquareBox n), U.card = k ∧ c/(c+(n:ℝ)^(1/4:ℝ)/k) ≤
      clue (gibbs (criticalSquare n) g ∅ (fun _ ↦ false)) totalSpin U := by
  let μ := gibbs (criticalSquare n) g ∅ (fun _ ↦ false)
  let v := variance μ totalSpin
  let E := (Fintype.card (SquareBox n):ℝ)^2/k
  let w := (n:ℝ)^(15/4:ℝ)
  have hN : Fintype.card (SquareBox n) = n^2 := by simp [SquareBox, pow_two]
  have hN' : 1 < Fintype.card (SquareBox n) := by rw [hN]; nlinarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw : 0 < w := Real.rpow_pos_of_pos hn' _
  have hv : 0 < v := (mul_pos hc hw).trans_le hvar
  have hE : 0 ≤ E := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨U, hU, hval⟩ := exists_uniformSize_magnetization_mask μ (gibbs_pos _ _ _ _) k hk
    (by rw [hN]; exact hkN) hN' hv
  refine ⟨U, hU, le_trans ?_ hval⟩
  change c/(c+(n:ℝ)^(1/4:ℝ)/k) ≤ v/(v+E)
  have he : E = w * ((n:ℝ)^(1/4:ℝ)/k) := by
    have he' : w * (n:ℝ)^(1/4:ℝ) = ((n:ℝ)^2)^2 := by
      unfold w
      rw [← Real.rpow_add hn', ← pow_mul, ← Real.rpow_natCast]
      congr 1
      norm_num
    unfold E
    rw [hN, Nat.cast_pow, ← mul_div_assoc, he']
  calc
    _ = (c*w)/(c*w+E) := by rw [he]; field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos hc hw) hE)
        (add_pos_of_pos_of_nonneg hv hE)]
      have hcv : c*w ≤ v := hvar
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcv) hE]

/-- From the two pointwise planar estimates, the one-arm estimate and
ferromagnetic comparisons to the matching k-site bounds, simultaneously
for free and plus boundary. The bulk lower estimate may start at large n. -/
theorem critical_square_matching (K : ℤ × ℤ → ℝ)
    (arm : (n : ℕ) → SquareBox n → ℕ → ℝ)
    {A a C : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hC : 0 ≤ C)
    (hd : ∀ n, DSS (criticalSquare n)) (hc : ∀ n, MonotoneBoundaryCoupling (criticalSquare n))
    (hK : ∀ z : ℤ × ℤ, z ≠ 0 → K z ≤ A*(max z.1.natAbs z.2.natAbs : ℝ)^(-1/4:ℝ))
    (hDom : ∀ (n : ℕ) (x y : SquareBox n), corr (criticalSquare n) x y ≤ K (gridOffset x y))
    (n₀ : ℕ) (hbulk : ∀ n ≥ n₀, ∀ x y : SquareBox n, n/16 ≤ squareMargin x →
      n/16 ≤ squareMargin y → n/16 ≤ gridDist x y →
      a*(n:ℝ)^(-1/4:ℝ) ≤ corr (criticalSquare n) x y)
    (hcompare : ∀ (n : ℕ) (x : SquareBox n) (r : ℕ), 0 < r → r ≤ squareMargin x →
      |spinMean (criticalSquarePlus n) x| ≤ arm n x r)
    (hArm : ∀ (n : ℕ) (x : SquareBox n) (r : ℕ), 0 < r → r ≤ squareMargin x →
      arm n x r ≤ C*(r:ℝ)^(-1/8:ℝ))
    (hraw : ∀ (n m ℓ : ℕ) (h : ℓ+m ≤ n) (x y : SquareBox m), corr (criticalSquare m) x y ≤
      (criticalSquarePlus n).mean (fun s ↦ spin (s.val (squareInsert m n ℓ h x)) *
        spin (s.val (squareInsert m n ℓ h y))))
    (hcov : ∀ (n : ℕ) (x y : SquareBox n), 0 ≤ spinCov (criticalSquarePlus n) x y) :
    ∃ (c B : ℝ) (N : ℕ), 0 < c ∧ 0 < B ∧ ∀ n ≥ N, ∀ g : SquareBox n → ℝ,
      g = 0 ∨ g = squarePlusField →
      let μ := gibbs (criticalSquare n) g ∅ (fun _ ↦ false)
      (∀ U : Finset (SquareBox n), clue μ totalSpin U ≤ min 1 (B*(U.card:ℝ)/(n:ℝ)^(1/4:ℝ))) ∧
      (∀ k : ℕ, 0 < k → k ≤ n^2 → ∃ U : Finset (SquareBox n), U.card = k ∧
        c/(c+(n:ℝ)^(1/4:ℝ)/k) ≤ clue μ totalSpin U) := by
  let a₀ := a/(16:ℝ)^4
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have hfree (n : ℕ) (hn : max 16 n₀ ≤ n) :
      a₀*(n:ℝ)^(15/4:ℝ) ≤ ∑ x, ∑ y, corr (criticalSquare n) x y :=
    square_free_bulk_variance n (by omega) ha (hc n) (hbulk n (by omega))
  obtain ⟨a', N, ha', hvar⟩ := critical_plus_square_variance a₀ (C*(16:ℝ)^(1/8:ℝ))
    ha₀ (by positivity) (max 16 n₀) hfree (square_plus_bulk_oneArm arm hC hcompare hArm) hraw hcov
  let c := min a₀ a'
  have hc' : 0 < c := lt_min ha₀ ha'
  refine ⟨c, (1+12*A)^2/c, max N (max 16 n₀), hc', by positivity, ?_⟩
  intro n hn g hg
  have hn' : 0 < n := by omega
  have hv : c*(n:ℝ)^(15/4:ℝ) ≤ variance (gibbs (criticalSquare n) g ∅ (fun _ ↦ false)) totalSpin := by
    rcases hg with rfl | rfl
    · have : Nonempty (SquareBox n) := ⟨⟨⟨0,hn'⟩,⟨0,hn'⟩⟩⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        ((hfree n (by omega)).trans_eq (magnetization_variance_rows _).symm)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hvar n (by omega))
  have hrows := square_correlation_rows n hn' (criticalSquare n) hA
    (square_twoPoint_upper_of_infinite K hK hDom n)
  exact ⟨square_clue_from_variance_scaling n hn' g (hd n) (hc n) (by positivity) hc' hrows hv,
    square_clue_lower_of_variance n (by omega) g hc' hv⟩

end Ising
