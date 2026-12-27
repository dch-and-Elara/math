import Ising.PlanarBulk

namespace Ising

open Finset
open scoped BigOperators Filter Topology
set_option maxHeartbeats 1800000

/-- Infinite-plane critical two-point upper bound (DCHN Proposition 27) and
free-domain GKS monotonicity. The distance is the maximum coordinate norm. -/
theorem square_twoPoint_upper_of_infinite (K : ℤ × ℤ → ℝ) {A : ℝ}
    (hK : ∀ z : ℤ × ℤ, z ≠ 0 → K z ≤ A*(max z.1.natAbs z.2.natAbs : ℝ)^(-1/4:ℝ))
    (hDom : ∀ (n : ℕ) (x y : SquareBox n), corr (criticalSquare n) x y ≤ K (gridOffset x y)) :
    ∀ (n : ℕ) (x y : SquareBox n), x ≠ y →
      corr (criticalSquare n) x y ≤ A * (gridDist x y : ℝ)^(-1/4:ℝ) := by
  intro n x y h
  apply (hDom n x y).trans
  have hz : gridOffset x y ≠ 0 := by
    intro hz
    apply h
    apply (gridDist_zero x y).mp
    simp [gridDist, hz]
  simpa only [gridDist, Nat.cast_max] using hK (gridOffset x y) hz

/-- One-arm comparison in a square of integer radius inside the box. The first
input packages the Edwards–Sokal identity and the FK domain-Markov comparison.
The second input is the upper half of the uniform boundary one-arm estimate. -/
theorem square_plus_bulk_oneArm
    (arm : (n : ℕ) → SquareBox n → ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hcompare : ∀ (n : ℕ) (x : SquareBox n) (r : ℕ), 0 < r → r ≤ squareMargin x →
      |spinMean (criticalSquarePlus n) x| ≤ arm n x r)
    (hArm : ∀ (n : ℕ) (x : SquareBox n) (r : ℕ), 0 < r → r ≤ squareMargin x →
      arm n x r ≤ A*(r:ℝ)^(-1/8:ℝ)) :
    ∀ (n : ℕ) (x : SquareBox n), 8 ≤ n → n/8 ≤ squareMargin x →
      |spinMean (criticalSquarePlus n) x| ≤ (A*(16:ℝ)^(1/8:ℝ))*(n:ℝ)^(-1/8:ℝ) := by
  intro n x hn hx
  have hr : 0 < n/8 := by omega
  have hnr : (n:ℝ) ≤ 16*((n/8:ℕ):ℝ) := by exact_mod_cast (show n ≤ 16*(n/8) by omega)
  have hratio : (n:ℝ)/16 ≤ ((n/8:ℕ):ℝ) :=
    (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ((hcompare n x _ hr hx).trans (hArm n x _ hr hx)).trans (by
    have hrpow := Real.rpow_le_rpow_of_nonpos (div_pos hn' (by norm_num)) hratio
      (by norm_num : (-1/8:ℝ) ≤ 0)
    rw [Real.div_rpow hn'.le (by norm_num), neg_div,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16), div_inv_eq_mul]
      at hrpow
    rw [← neg_div] at hrpow
    calc
      _ ≤ A * ((n:ℝ)^(-1/8:ℝ) * (16:ℝ)^(1/8:ℝ)) := mul_le_mul_of_nonneg_left hrpow hA
      _ = _ := by ring)

theorem square_clue_from_variance_scaling (n : ℕ) (hn : 0 < n) (g : SquareBox n → ℝ)
    (hd : DSS (criticalSquare n)) (hc : MonotoneBoundaryCoupling (criticalSquare n))
    {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hrows : ∀ x, rowSusceptibility (criticalSquare n) x ≤ A*(n:ℝ)^(7/4:ℝ))
    (hv : a*(n:ℝ)^(15/4:ℝ) ≤ variance (gibbs (criticalSquare n) g ∅ (fun _ ↦ false)) totalSpin)
    (U : Finset (SquareBox n)) :
    clue (gibbs (criticalSquare n) g ∅ (fun _ ↦ false)) totalSpin U ≤
      min 1 ((A^2/a)*(U.card:ℝ)/(n:ℝ)^(1/4:ℝ)) := by
  let μ := gibbs (criticalSquare n) g ∅ (fun _ ↦ false)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv' := (mul_pos ha (Real.rpow_pos_of_pos hn' _)).trans_le hv
  apply le_min
  · apply (div_le_iff₀ hv').mpr
    simp only [one_mul]
    exact project_contracts_sq μ (gibbs_pos _ _ _ _) (center μ totalSpin) U
  · apply (deterministic_magnetization_upper (criticalSquare n) hd hc g
      (mul_nonneg hA (Real.rpow_nonneg hn'.le _)) hrows U hv').trans
    have hnum : 0 ≤ (U.card:ℝ)*(A*(n:ℝ)^(7/4:ℝ))^2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    apply (div_le_div_of_nonneg_left hnum (mul_pos ha (Real.rpow_pos_of_pos hn' _)) hv).trans
    apply le_of_eq
    have hpow : ((n:ℝ)^(7/4:ℝ))^2 * (n:ℝ)^(1/4:ℝ) = (n:ℝ)^(15/4:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
      congr 1
      norm_num
    rw [mul_pow, ← hpow]
    field_simp

/-- Free box application. The lower input is the CHI scaling bound between
uniformly separated compact bulk windows, rather than a variance input. -/
theorem critical_free_square_clue (n : ℕ) (hn : 16 ≤ n)
    (hd : DSS (criticalSquare n)) (hc : MonotoneBoundaryCoupling (criticalSquare n))
    {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hpoint : ∀ x y, x ≠ y → corr (criticalSquare n) x y ≤ A*(gridDist x y:ℝ)^(-1/4:ℝ))
    (hbulk : ∀ x y, n/16 ≤ squareMargin x → n/16 ≤ squareMargin y →
      n/16 ≤ gridDist x y → a*(n:ℝ)^(-1/4:ℝ) ≤ corr (criticalSquare n) x y)
    (U : Finset (SquareBox n)) :
    clue (zeroLaw (criticalSquare n)) totalSpin U ≤
      min 1 ((((1+12*A)^2)/(a/(16:ℝ)^4))*(U.card:ℝ)/(n:ℝ)^(1/4:ℝ)) := by
  have hp : 0 < n := by omega
  have : Nonempty (SquareBox n) := ⟨⟨⟨0,hp⟩,⟨0,hp⟩⟩⟩
  apply square_clue_from_variance_scaling n hp 0 hd hc (by positivity) (by positivity)
    (square_correlation_rows n hp (criticalSquare n) hA hpoint) _ U
  exact (square_free_bulk_variance n hn ha hc hbulk).trans_eq (magnetization_variance_rows _).symm

lemma exists_small_bulk_ratio {a C : ℝ} (ha : 0 < a) :
    ∃ L : ℕ, 8 ≤ L ∧ C^2*((1:ℝ)/L)^(1/4:ℝ) ≤ a/2 := by
  let z := 2*(C^2+1)/a
  have hz : 0 < z := div_pos (by positivity) ha
  obtain ⟨L, hL⟩ := exists_nat_gt (max (8:ℝ) (z^4))
  have hL₈ : 8 ≤ L := by exact_mod_cast ((le_max_left _ (z^4)).trans hL.le)
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hLz : z^4 ≤ (L:ℝ) := (le_max_right _ _).trans hL.le
  have hzr : (z^4)^(1/4:ℝ) = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    rw [show ((4:ℕ):ℝ)*(1/4:ℝ) = 1 by norm_num, Real.rpow_one]
  have hzz := Real.rpow_le_rpow (pow_nonneg hz.le 4) hLz (by norm_num : (0:ℝ) ≤ 1/4)
  rw [hzr] at hzz
  refine ⟨L, hL₈, ?_⟩
  rw [Real.div_rpow zero_le_one hL₀.le, Real.one_rpow, ← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hL₀ _)).mpr
  have he : a/2*z = C^2+1 := by dsimp [z]; field_simp
  linarith only [he, mul_le_mul_of_nonneg_left hzz (by positivity : 0 ≤ a/2)]

/-- Bulk subtraction yields a uniform positive variance constant for large
plus boxes. The external hypotheses are the free variance lower estimate,
one-arm control at distance at least n/8, GKS and FKG. -/
theorem critical_plus_square_variance (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (n₀ : ℕ)
    (hfree : ∀ m ≥ n₀, a*(m:ℝ)^(15/4:ℝ) ≤ ∑ x, ∑ y, corr (criticalSquare m) x y)
    (honeArm : ∀ (n : ℕ) (x : SquareBox n), 8 ≤ n → n/8 ≤ squareMargin x →
      |spinMean (criticalSquarePlus n) x| ≤ C*(n:ℝ)^(-1/8:ℝ))
    (hraw : ∀ (n m ℓ : ℕ) (h : ℓ+m ≤ n) (x y : SquareBox m), corr (criticalSquare m) x y ≤
      (criticalSquarePlus n).mean (fun s ↦ spin (s.val (squareInsert m n ℓ h x)) *
        spin (s.val (squareInsert m n ℓ h y))))
    (hcov : ∀ (n : ℕ) (x y : SquareBox n), 0 ≤ spinCov (criticalSquarePlus n) x y) :
    ∃ (a' : ℝ) (N : ℕ), 0 < a' ∧ ∀ n ≥ N,
      a'*(n:ℝ)^(15/4:ℝ) ≤ variance (criticalSquarePlus n) totalSpin := by
  obtain ⟨L, hL, hratio⟩ := exists_small_bulk_ratio (C := C) ha
  have hL₀ : 0 < L := by omega
  have hLp : 0 < (L:ℝ) := by exact_mod_cast hL₀
  refine ⟨(a/2)*((1:ℝ)/(2*L))^(15/4:ℝ), L*max 2 n₀, by positivity, ?_⟩
  intro n hn
  let m := n/L
  have hm₀ : max 2 n₀ ≤ m := (Nat.le_div_iff_mul_le hL₀).mpr (by simpa [Nat.mul_comm] using hn)
  have hm : 0 < m := by omega
  have hnn : 8 ≤ n := (hL.trans (Nat.le_mul_of_pos_right L (by positivity : 0 < max 2 n₀))).trans hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmul : m*L ≤ n := Nat.div_mul_le_self n L
  have hm₄ : m ≤ n/4 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact (Nat.mul_le_mul_left m (by omega)).trans hmul
  have hmlo : n ≤ m*(2*L) := by
    have heq : n%L + L*m = n := Nat.mod_add_div _ _
    have hrem : n%L ≤ L := (Nat.mod_lt n hL₀).le
    have hmL : L ≤ L*m := Nat.le_mul_of_pos_right L hm
    calc
      n = n%L + L*m := heq.symm
      _ ≤ L*m + L*m := add_le_add (hrem.trans hmL) (le_refl _)
      _ = _ := by ring
  have hrupper : (m:ℝ)/n ≤ 1/(L:ℝ) := by
    apply (div_le_div_iff₀ hn' hLp).mpr
    rw [one_mul]
    exact_mod_cast hmul
  have hrlower : (1:ℝ)/(2*L) ≤ (m:ℝ)/n := by
    apply (div_le_div_iff₀ (by positivity) hn').mpr
    rw [one_mul]
    exact_mod_cast hmlo
  have hsmall : C^2*((m:ℝ)/n)^(1/4:ℝ) ≤ a/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrupper (by norm_num)) (sq_nonneg _)).trans hratio
  have he : n/4 + m ≤ n := by omega
  have hb := plus_square_variance_from_bulk n m (by omega) hm (squareInsert m n (n/4) he)
    ha hC hsmall (hfree m (le_max_right _ _ |>.trans hm₀))
    (fun x ↦ honeArm n _ hnn ((show n/8 ≤ min (n/4) (n-(n/4+m)) by omega).trans
      (squareInsert_margin m n (n/4) he x))) (hraw n m (n/4) he) (hcov n)
  apply le_trans _ hb
  have hscale : (n:ℝ)/(2*L) ≤ m := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*L)).mpr
    exact_mod_cast hmlo
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ (1:ℝ)/(2*L)) hn'.le]
  rw [show (1:ℝ)/(2*L)*n = n/(2*L) by ring]
  gcongr

theorem critical_plus_square_clue {A a C : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hC : 0 ≤ C)
    (hd : ∀ n, DSS (criticalSquare n)) (hc : ∀ n, MonotoneBoundaryCoupling (criticalSquare n))
    (hpoint : ∀ (n : ℕ) (x y : SquareBox n), x ≠ y →
      corr (criticalSquare n) x y ≤ A*(gridDist x y:ℝ)^(-1/4:ℝ))
    (hbulk : ∀ (n : ℕ), 16 ≤ n → ∀ x y : SquareBox n,
      n/16 ≤ squareMargin x → n/16 ≤ squareMargin y → n/16 ≤ gridDist x y →
      a*(n:ℝ)^(-1/4:ℝ) ≤ corr (criticalSquare n) x y)
    (honeArm : ∀ (n : ℕ) (x : SquareBox n), 8 ≤ n → n/8 ≤ squareMargin x →
      |spinMean (criticalSquarePlus n) x| ≤ C*(n:ℝ)^(-1/8:ℝ))
    (hraw : ∀ (n m ℓ : ℕ) (h : ℓ+m ≤ n) (x y : SquareBox m), corr (criticalSquare m) x y ≤
      (criticalSquarePlus n).mean (fun s ↦ spin (s.val (squareInsert m n ℓ h x)) *
        spin (s.val (squareInsert m n ℓ h y))))
    (hcov : ∀ (n : ℕ) (x y : SquareBox n), 0 ≤ spinCov (criticalSquarePlus n) x y) :
    ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ n ≥ N, ∀ U : Finset (SquareBox n),
      clue (criticalSquarePlus n) totalSpin U ≤ min 1 (B*(U.card:ℝ)/(n:ℝ)^(1/4:ℝ)) := by
  obtain ⟨a', N, ha', hvar⟩ := critical_plus_square_variance (a/(16:ℝ)^4) C (by positivity) hC 16
    (fun m hm ↦ square_free_bulk_variance m hm ha (hc m) (hbulk m hm)) honeArm hraw hcov
  refine ⟨(1+12*A)^2/a', max N 1, by positivity, ?_⟩
  intro n hn U
  have hN : N ≤ n := (le_max_left _ _).trans hn
  have hn' : 0 < n := (le_max_right _ _).trans hn
  exact square_clue_from_variance_scaling n hn' _ (hd n) (hc n) (by positivity) ha'
    (square_correlation_rows n hn' (criticalSquare n) hA (hpoint n)) (hvar n hN) U

end Ising
