import Ising.PlanarBox
import Ising.PopulationMoment

namespace Ising

open Finset
open scoped BigOperators
set_option maxHeartbeats 1800000

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {B : Finset V} {η : Config V}

noncomputable def spinMean (μ : Law (State B η)) (x : V) : ℝ :=
  μ.mean (fun s ↦ spin (s.val x))

noncomputable def spinCov (μ : Law (State B η)) (x y : V) : ℝ :=
  μ.mean (fun s ↦ spin (s.val x)*spin (s.val y)) - spinMean μ x * spinMean μ y

lemma variance_expand (μ : Law (State B η)) (f : State B η → ℝ) :
    variance μ f = μ.mean (fun s ↦ (f s)^2) - (μ.mean f)^2 := by
  unfold variance center
  have h s : (f s-μ.mean f)^2 = (f s)^2 - (2*μ.mean f)*f s + (μ.mean f)^2 := by ring
  simp only [h, μ.mean_add, μ.mean_sub, μ.mean_smul, μ.mean_const]
  ring

theorem variance_sum_spins (μ : Law (State B η)) (e : I → V) :
    variance μ (fun s ↦ ∑ i, spin (s.val (e i))) =
      ∑ i, ∑ j, spinCov μ (e i) (e j) := by
  rw [variance_expand]
  simp only [spinCov, spinMean, sum_sub_distrib, pow_two, mul_sum, sum_mul, μ.mean_sum]
  congr 1 <;> exact sum_comm

theorem spin_subset_variance_le {J : Type*} [Fintype J] (μ : Law (State B η)) (e : J ↪ V)
    (hc : ∀ x y, 0 ≤ spinCov μ x y) :
    variance μ (fun s ↦ ∑ i, spin (s.val (e i))) ≤ variance μ totalSpin := by
  rw [variance_sum_spins, show totalSpin = (fun s : State B η ↦ ∑ i, spin (s.val (id i))) from rfl,
    variance_sum_spins]
  rw [← sum_map (univ : Finset J) e (fun x ↦ ∑ j, spinCov μ x (e j))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := univ.map e) (subset_univ _) (fun i _ _ ↦
    sum_nonneg (fun j _ ↦ hc i j)))
  apply sum_le_sum
  intro i _
  rw [← sum_map (univ : Finset J) e (spinCov μ i)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ hc i j

/-- GKS/FK supplies the raw correlation comparison, FKG supplies covariance
nonnegativity, and the one-arm estimate controls the means. -/
theorem plus_block_variance {n m : ℕ} (e : SquareBox m ↪ SquareBox n)
    {C : ℝ} (hC : 0 ≤ C)
    (hbulk : ∀ x, |spinMean (criticalSquarePlus n) (e x)| ≤ C)
    (hraw : ∀ x y, corr (criticalSquare m) x y ≤
      (criticalSquarePlus n).mean (fun s ↦ spin (s.val (e x))*spin (s.val (e y))))
    (hcov : ∀ x y, 0 ≤ spinCov (criticalSquarePlus n) x y) :
    (∑ x, ∑ y, corr (criticalSquare m) x y) - (m:ℝ)^4*C^2 ≤
      variance (criticalSquarePlus n) totalSpin := by
  apply le_trans _ (spin_subset_variance_le (criticalSquarePlus n) e hcov)
  rw [variance_sum_spins]
  have hx (x y : SquareBox m) : spinMean (criticalSquarePlus n) (e x) *
      spinMean (criticalSquarePlus n) (e y) ≤ C^2 := by
    calc
      _ ≤ |_| := le_abs_self _
      _ = |spinMean (criticalSquarePlus n) (e x)| * |spinMean (criticalSquarePlus n) (e y)| := abs_mul _ _
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul (hbulk x) (hbulk y) (abs_nonneg _) hC
  have he : (∑ _x : SquareBox m, ∑ _y : SquareBox m, C^2) = (m:ℝ)^4*C^2 := by
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [← he]
  simp only [← sum_sub_distrib]
  exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sub_le_sub (hraw x y) (hx x y)

def squareInsert (m n ℓ : ℕ) (h : ℓ+m ≤ n) : SquareBox m ↪ SquareBox n where
  toFun x := (⟨ℓ+x.1.val, by have := x.1.isLt; omega⟩, ⟨ℓ+x.2.val, by have := x.2.isLt; omega⟩)
  inj' x y he := by
    have h₁ := congrArg (fun z : SquareBox n ↦ z.1.val) he
    have h₂ := congrArg (fun z : SquareBox n ↦ z.2.val) he
    exact Prod.ext (Fin.ext (by simpa using h₁)) (Fin.ext (by simpa using h₂))

/-- Both coordinate distances to the edge, measured in lattice steps. -/
def squareMargin {n : ℕ} (x : SquareBox n) : ℕ :=
  min (min x.1.val (n-1-x.1.val)) (min x.2.val (n-1-x.2.val))

lemma squareInsert_margin (m n ℓ : ℕ) (h : ℓ+m ≤ n) (x : SquareBox m) :
    min ℓ (n-(ℓ+m)) ≤ squareMargin (squareInsert m n ℓ h x) := by
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  change min ℓ (n-(ℓ+m)) ≤
    min (min (ℓ+x.1.val) (n-1-(ℓ+x.1.val))) (min (ℓ+x.2.val) (n-1-(ℓ+x.2.val)))
  omega

/-- Counting two separated macroscopic windows in the free box. -/
theorem square_free_bulk_variance (n : ℕ) (hn : 16 ≤ n) {a : ℝ} (ha : 0 < a)
    (hc : MonotoneBoundaryCoupling (criticalSquare n))
    (hbulk : ∀ x y, n/16 ≤ squareMargin x → n/16 ≤ squareMargin y →
      n/16 ≤ gridDist x y → a * (n:ℝ)^(-1/4:ℝ) ≤ corr (criticalSquare n) x y) :
    (a/(16:ℝ)^4)*(n:ℝ)^(15/4:ℝ) ≤ ∑ x, ∑ y, corr (criticalSquare n) x y := by
  let m := n/8
  let L := squareInsert m n m (by dsimp [m]; omega)
  let R := squareInsert m n (4*m) (by dsimp [m]; omega)
  have hdist (x y : SquareBox m) : n/16 ≤ gridDist (L x) (R y) := by
    have hx := x.1.isLt
    have hy := y.1.isLt
    have he : (gridOffset (L x) (R y)).1 = ((4*m+y.1.val : ℕ) : ℤ) - ((m+x.1.val : ℕ) : ℤ) := rfl
    have hg : 0 ≤ (gridOffset (L x) (R y)).1 := by rw [he]; omega
    unfold gridDist
    apply le_trans _ (le_max_left _ _)
    have hh : ((n/16 : ℕ) : ℤ) ≤ ((gridOffset (L x) (R y)).1.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg hg, he]
      dsimp [m] at hx hy ⊢
      omega
    exact_mod_cast hh
  have hL x : n/16 ≤ squareMargin (L x) :=
    (show n/16 ≤ min m (n-(m+m)) by dsimp [m]; omega).trans (squareInsert_margin m n m _ x)
  have hR y : n/16 ≤ squareMargin (R y) :=
    (show n/16 ≤ min (4*m) (n-(4*m+m)) by dsimp [m]; omega).trans
      (squareInsert_margin m n (4*m) _ y)
  have hSum : (m:ℝ)^4*(a*(n:ℝ)^(-1/4:ℝ)) ≤ ∑ x, ∑ y, corr (criticalSquare n) x y := by
    have he : (m:ℝ)^4*(a*(n:ℝ)^(-1/4:ℝ)) =
        ∑ _x : SquareBox m, ∑ _y : SquareBox m, a*(n:ℝ)^(-1/4:ℝ) := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [he]
    apply (sum_le_sum (fun x _ ↦ sum_le_sum fun y _ ↦ hbulk _ _ (hL x) (hR y) (hdist x y))).trans
    rw [← sum_map (univ : Finset (SquareBox m)) L (fun x ↦ ∑ y, corr (criticalSquare n) x (R y))]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := univ.map L) (subset_univ _) fun i _ _ ↦
      sum_nonneg (fun j _ ↦ corr_nonneg _ hc i j))
    apply sum_le_sum
    intro x _
    rw [← sum_map (univ : Finset (SquareBox m)) R (corr (criticalSquare n) x)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ corr_nonneg _ hc x y
  have hfloor : (n:ℝ)/16 ≤ (m:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    exact_mod_cast (show n ≤ m*16 by dsimp [m]; omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrpow : (n:ℝ)^4 * (n:ℝ)^(-1/4:ℝ) = (n:ℝ)^(15/4:ℝ) := by
    have he : (n:ℝ)^(4:ℕ) = (n:ℝ)^((4:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    rw [he, ← Real.rpow_add hn']
    congr 1
    norm_num
  apply le_trans _ hSum
  calc
    _ = ((n:ℝ)/16)^4*(a*(n:ℝ)^(-1/4:ℝ)) := by rw [← hrpow, div_pow]; ring
    _ ≤ _ := by gcongr

/-- Arithmetic of the small-bulk-box argument for plus boundary. -/
theorem plus_square_variance_from_bulk (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (e : SquareBox m ↪ SquareBox n)
    {a C : ℝ} (_ha : 0 < a) (hC : 0 ≤ C)
    (hsmall : C^2*((m:ℝ)/n)^(1/4:ℝ) ≤ a/2)
    (hfree : a*(m:ℝ)^(15/4:ℝ) ≤ ∑ x, ∑ y, corr (criticalSquare m) x y)
    (hbulk : ∀ x, |spinMean (criticalSquarePlus n) (e x)| ≤ C*(n:ℝ)^(-1/8:ℝ))
    (hraw : ∀ x y, corr (criticalSquare m) x y ≤
      (criticalSquarePlus n).mean (fun s ↦ spin (s.val (e x))*spin (s.val (e y))))
    (hcov : ∀ x y, 0 ≤ spinCov (criticalSquarePlus n) x y) :
    (a/2)*(m:ℝ)^(15/4:ℝ) ≤ variance (criticalSquarePlus n) totalSpin := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb := plus_block_variance e (mul_nonneg hC (Real.rpow_nonneg hn'.le _)) hbulk hraw hcov
  have he : (m:ℝ)^4*(C*(n:ℝ)^(-1/8:ℝ))^2 =
      (m:ℝ)^(15/4:ℝ)*(C^2*((m:ℝ)/n)^(1/4:ℝ)) := by
    rw [Real.div_rpow hm'.le hn'.le, mul_pow]
    have hh (z : ℝ) (hz : 0 ≤ z) : (z^(-1/8:ℝ))^2 = z^(-1/4:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
      congr 1
      norm_num
    have hg : (m:ℝ)^(15/4:ℝ)*(m:ℝ)^(1/4:ℝ) = (m:ℝ)^4 := by
      rw [← Real.rpow_add hm', ← Real.rpow_natCast]
      congr 1
      norm_num
    rw [hh _ hn'.le, div_eq_mul_inv ((m:ℝ)^(1/4:ℝ)), ← Real.rpow_neg hn'.le]
    rw [show (-(1/4 : ℝ)) = -1/4 by ring]
    linear_combination - C^2 * (n:ℝ)^(-1/4:ℝ) * hg
  rw [he] at hb
  have herror := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hm'.le (15/4))
  linarith

end Ising
