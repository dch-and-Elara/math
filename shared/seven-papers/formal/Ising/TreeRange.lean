import Ising.InfiniteTree

namespace Ising

open Finset
open scoped BigOperators

/-- Number of sites at distance strictly below R from the center, for R ≥ 1. -/
def nearCount (b R : ℕ) : ℕ := 1 + (b+1) * ∑ j ∈ range (R-1), b^j

lemma sq_le_nearCount (b R : ℕ) (hb : 2 ≤ b) (hR : 1 ≤ R) : R^2 ≤ nearCount b R := by
  have hpow (n : ℕ) : n+1 ≤ b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (show n+1+1 ≤ (n+1)*2 by omega).trans (Nat.mul_le_mul ih hb)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  clear hR
  change (n+1)^2 ≤ 1 + (b+1) * ∑ j ∈ range n, b^j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hincr : 3*(n+1) ≤ (b+1)*b^n := Nat.mul_le_mul (by omega) (hpow n)
    nlinarith only [ih, hincr]

/-- Bernoulli's inequality interpolates between a linear revealment estimate
and the unconditional bound 1. This gives a stronger remainder than the
layer-counting argument, without introducing information-theoretic inputs. -/
theorem tree_range_interpolation (R : ℕ) {q δ : ℝ} (hq : 0 ≤ q) (hsub : q < 1) (hδ : 0 ≤ δ) :
    min 1 (δ/(1-q)^2) ≤ ((R:ℝ)*Real.sqrt δ + q^R)^2 := by
  let t := Real.sqrt δ / (1-q)
  have hd := sub_pos.mpr hsub
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hd.le
  have ht' : t*(1-q) = Real.sqrt δ := div_mul_cancel₀ _ hd.ne'
  have hbern : 1 ≤ (R:ℝ)*(1-q) + q^R := by
    have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ q-1) R
    rw [show 1+(q-1) = q by ring] at h
    linarith
  rcases le_total t 1 with h | h
  · apply (min_le_right _ _).trans
    have he : δ/(1-q)^2 = t^2 := by unfold t; rw [div_pow, Real.sq_sqrt hδ]
    rw [he]
    apply pow_le_pow_left₀ ht _ 2
    have h₁ := mul_le_mul_of_nonneg_left hbern ht
    have h₂ := mul_le_of_le_one_left (pow_nonneg hq R) h
    rw [← ht']
    linarith only [h₁, h₂]
  · apply (min_le_left _ _).trans
    apply one_le_pow₀
    apply hbern.trans
    have hle : 1-q ≤ Real.sqrt δ := ht' ▸ le_mul_of_one_le_left hd.le h
    exact add_le_add_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg R)) _

theorem tree_range_from_spectral (b R : ℕ) (hb : 2 ≤ b) (hR : 1 ≤ R)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hsub : θ*Real.sqrt b < 1) (hδ : 0 ≤ δ) :
    min 1 (δ * ballStrictBound b θ) ≤
      (Real.sqrt (δ * nearCount b R) + Real.sqrt (((b:ℝ)*θ^2)^R))^2 := by
  let q := θ * Real.sqrt b
  have hq : 0 ≤ q := mul_nonneg hθ (Real.sqrt_nonneg _)
  have hlin : δ * ballStrictBound b θ ≤ δ/(1-q)^2 := by
    unfold ballStrictBound
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hδ (sub_le_self _ (sq_nonneg _))) (sq_nonneg _)
  have he : ((b:ℝ)*θ^2)^R = (q^R)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    have hq2 : q^2 = (b:ℝ)*θ^2 := by
      unfold q
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
    rw [hq2]
  have hcount : (R:ℝ)^2 ≤ (nearCount b R:ℝ) := by exact_mod_cast sq_le_nearCount b R hb hR
  have hnear : (R:ℝ)*Real.sqrt δ ≤ Real.sqrt (δ * nearCount b R) := by
    rw [Real.sqrt_mul hδ, mul_comm (Real.sqrt δ)]
    gcongr
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hcount
  rw [he, Real.sqrt_sq (pow_nonneg hq R)]
  exact ((min_le_min_left 1 hlin).trans (tree_range_interpolation R hq hsub hδ)).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hnear _) _)

/-- 2637, all finite supports of the infinite broadcast. Even the factor
R+1 on the far term can be omitted in this spectral proof. -/
theorem freeBroadcast_range_bound (b R : ℕ) (hb : 2 ≤ b) (hR : 1 ≤ R) (β : ℝ)
    (hβ : 0 ≤ β) (hGibbs : FiniteBroadcastGibbs b β hβ) (hK : BallTwoPoint b β hβ)
    (hSub : Real.tanh β * Real.sqrt b < 1)
    (hd : ∀ r, DSS (ballInteraction b r β hβ))
    (hc : ∀ r, MonotoneBoundaryCoupling (ballInteraction b r β hβ))
    (S : Finset (TreeVertex b)) (q : Law (Finset S)) (f : ZeroState S → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ) :
    jointClue (treeCylinder (freeBroadcastMeasure b β) (treeSubsetEmbed S)) q f ≤
      (Real.sqrt (δ * nearCount b R) + Real.sqrt (((b:ℝ)*(Real.tanh β)^2)^R))^2 := by
  have hθ : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  exact (freeBroadcast_strict_bound b (by omega) β hβ hGibbs hK hSub hd hc S q f hδ hmax).trans
    (tree_range_from_spectral b R hb hR hθ hSub hδ)

end Ising
