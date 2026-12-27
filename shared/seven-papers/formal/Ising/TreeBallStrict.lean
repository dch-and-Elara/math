import Ising.TreeModel

namespace Ising

open Finset Filter
open scoped BigOperators Topology

set_option maxHeartbeats 1800000

def ballDepth (b : ℕ) : (r : ℕ) → RegularBall b r → ℕ
  | 0, _ => 0
  | _+1, Sum.inl _ => 0
  | r+1, Sum.inr (_, x) => wordDepth b r x + 1

noncomputable def ballRow (b r : ℕ) (θ α : ℝ) (x : RegularBall b r) : ℝ :=
  ∑ y : RegularBall b r, θ ^ ballDist b r x y * (α ^ ballDepth b r y / α ^ ballDepth b r x)

lemma ballRow_root (b r : ℕ) (θ α : ℝ) (x : PUnit) :
    ballRow b (r+1) θ α (Sum.inl x) =
      1 + (b+1 : ℕ) * ((θ*α) * wordDown b r (θ*α)) := by
  unfold ballRow wordDown
  change (∑ y : PUnit ⊕ (Fin (b+1) × WordTree b r), θ ^ ballDist b (r+1) (Sum.inl x) y *
    (α ^ ballDepth b (r+1) y / α ^ ballDepth b (r+1) (Sum.inl x))) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, ballDepth, ballDist, pow_zero,
    div_one, one_mul, pow_succ,
    sum_const, card_univ, Fintype.card_fin, Fintype.card_punit, Nat.cast_one, nsmul_eq_mul]
  congr 2
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_pow]
  ring

lemma ballRow_branch (b r : ℕ) (θ α : ℝ) (hα : 0 < α) (i : Fin (b+1)) (x : WordTree b r) :
    ballRow b (r+1) θ α (Sum.inr (i,x)) =
      wordRow b r θ α x + (θ/α)^(wordDepth b r x+1) *
        (1 + (b : ℝ) * (θ*α) * wordDown b r (θ*α)) := by
  classical
  let q := θ/α
  let u := θ*α
  let d := wordDepth b r x+1
  have hRoot : θ^d * (1 / α^d) = q^d := by
    dsimp only [q]
    rw [div_pow]
    simp [div_eq_mul_inv]
  have hOff (y : WordTree b r) :
      θ^(d+(wordDepth b r y+1)) * (α^(wordDepth b r y+1) / α^d) =
        q^d * (u^(wordDepth b r y) * u) := by
    simp only [q, u, pow_add, pow_one, mul_pow, div_eq_mul_inv]
    ring
  have hSame (y : WordTree b r) :
      α^(wordDepth b r y+1) / α^d = α^(wordDepth b r y) / α^(wordDepth b r x) := by
    dsimp only [d]
    simp only [pow_succ]
    field_simp
  have hCard : ((univ : Finset (Fin (b+1))).erase i).card = b := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  unfold ballRow wordRow
  change (∑ y : PUnit ⊕ (Fin (b+1) × WordTree b r), θ ^ ballDist b (r+1) (Sum.inr (i,x)) y *
    (α ^ ballDepth b (r+1) y / α ^ d)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ballDist, ballDepth, pow_zero, Fintype.sum_unique]
  rw [show θ^(wordDepth b r x + 1) * (1 / α^d) = q^d from hRoot]
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hOffSum : (∑ j ∈ (univ : Finset (Fin (b+1))).erase i, ∑ y : WordTree b r,
      θ ^ (if i = j then wordDist b r x y else d + (wordDepth b r y + 1)) *
        (α^(wordDepth b r y+1) / α^d)) = (b : ℝ) * (q^d * (wordDown b r u * u)) := by
    calc
      _ = ∑ j ∈ (univ : Finset (Fin (b+1))).erase i, q^d * (wordDown b r u * u) := by
        apply sum_congr rfl
        intro j hj
        have hji := (mem_erase.mp hj).1
        simp only [ite_eq_right (Ne.symm hji), hOff, wordDown, mul_sum, sum_mul]
      _ = _ := by simp [sum_const, nsmul_eq_mul, hCard]
  rw [hOffSum]
  simp only [ite_true, hSame]
  change q^d + ((b : ℝ) * (q^d * (wordDown b r u * u)) + _) =
    _ + q^d * (1 + (b : ℝ) * u * wordDown b r u)
  ring

noncomputable def ballStrictBound (b : ℕ) (θ : ℝ) : ℝ :=
  (1-θ^2)/(1-θ*Real.sqrt b)^2

/-- A uniform strict-region bound for centered regular balls, allowing every
configuration, mask, field, and pinning supported in the ball. -/
theorem regular_ball_strict_clue (b r : ℕ) (hb : 1 ≤ b) (β : ℝ) (hβ : 0 ≤ β)
    (hFree : BallTwoPoint b β hβ) (hSub : Real.tanh β * Real.sqrt b < 1)
    (hd : DSS (ballInteraction b r β hβ)) (hc : MonotoneBoundaryCoupling (ballInteraction b r β hβ))
    {B : Finset (RegularBall b r)} {η : Config (RegularBall b r)}
    (g : RegularBall b r → ℝ) (q : Law (Finset (RegularBall b r))) (f : State B η → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ) :
    jointClue (gibbs (ballInteraction b r β hβ) g B η) q f ≤
      min 1 (δ * ballStrictBound b (Real.tanh β)) := by
  let J := ballInteraction b r β hβ
  let θ := Real.tanh β
  let α := (Real.sqrt (b : ℝ))⁻¹
  let a := θ*Real.sqrt b
  let u := θ*α
  let A := 1/(1-a)
  let C := (1-θ^2)/(1-a)^2
  have hθ : 0 ≤ θ := by
    unfold θ
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hs : 1 ≤ Real.sqrt (b : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hb)
  have hα : 0 < α := inv_pos.mpr (Real.sqrt_pos_of_pos hb')
  have hBalance : (b : ℝ) * α^2 = 1 := by
    dsimp [α]
    rw [inv_pow, Real.sq_sqrt hb'.le, mul_inv_cancel₀ hb'.ne']
  have ha : θ/α = a := by simp [α, a, div_inv_eq_mul]
  have hai : 0 ≤ a := mul_nonneg hθ (Real.sqrt_nonneg _)
  have ha1 : a < 1 := hSub
  have hA : 1 ≤ A := (le_div_iff₀ (sub_pos.mpr ha1)).mpr (by linarith)
  have haA : 1 + a*A = A := by dsimp [A]; field_simp; ring
  have hqu : (b : ℝ) * u = a := by
    rw [← ha]
    apply (eq_div_iff hα.ne').mpr
    calc
      _ = θ * ((b : ℝ) * α^2) := by unfold u; ring
      _ = θ := by rw [hBalance, mul_one]
  have hDown n : wordDown b n u ≤ A := by
    induction n with
    | zero =>
      change (∑ _ : PUnit, u^0) ≤ A
      simpa using hA
    | succ n ih =>
      rw [wordDown_succ, hqu, ← haA]
      gcongr
  have hu : 0 ≤ u := mul_nonneg hθ hα.le
  have hua : u ≤ a := hqu ▸ le_mul_of_one_le_left hu (by exact_mod_cast hb : (1:ℝ) ≤ b)
  have hprod : u*a = θ^2 := by rw [← ha]; unfold u; field_simp
  have hroot : A + u*A ≤ C := by
    have hden : 0 < 1-a := sub_pos.mpr ha1
    dsimp only [A, C]
    field_simp
    linarith only [hua, hprod]
  have hC : 1 ≤ C := hA.trans ((le_add_of_nonneg_right (mul_nonneg hu
    (zero_le_one.trans hA))).trans hroot)
  have hrow (n : ℕ) (x : RegularBall b n) : ballRow b n θ α x ≤ C := by
    cases n with
    | zero =>
      change (∑ _ : PUnit, θ^0*(α^0/α^0)) ≤ _
      simp only [pow_zero, div_one, mul_one, Fintype.sum_unique]
      exact hC
    | succ n =>
      change PUnit ⊕ (Fin (b+1) × WordTree b n) at x
      cases x with
      | inl x =>
        rw [ballRow_root]
        change 1 + (↑(b+1) : ℝ)*(u*wordDown b n u) ≤ _
        calc
          _ ≤ 1 + (↑(b+1) : ℝ)*(u*A) := by gcongr; exact hDown n
          _ = (1+a*A) + u*A := by rw [Nat.cast_succ, ← hqu]; ring
          _ ≤ _ := by rw [haA]; exact hroot
      | inr x =>
        obtain ⟨i,y⟩ := x
        rw [ballRow_branch b n θ α hα i y, ha]
        change wordRow b n θ α y + a^(wordDepth b n y+1)*(1+(b:ℝ)*u*wordDown b n u) ≤ _
        have hh : 1+(b:ℝ)*u*wordDown b n u ≤ A := by rw [hqu, ← haA]; gcongr; exact hDown n
        have h2 := word_row_with_parent b n hb θ α hθ hα hBalance (ha.symm ▸ ha1) y
        rw [ha] at h2
        exact (add_le_add_right (mul_le_mul_of_nonneg_left hh (pow_nonneg hai _)) _).trans h2
  have hNorm : matrixNorm (correlationMatrix J) ≤ ballStrictBound b θ := by
    change _ ≤ C
    apply corr_norm_le_weighted_rows J hc (fun x ↦ α^ballDepth b r x) (fun _ ↦ pow_pos hα _)
      (zero_le_one.trans hC)
    intro x
    change ∑ y, corr (ballInteraction b r β hβ) x y *
      (α ^ ballDepth b r y / α ^ ballDepth b r x) ≤ _
    simp_rw [hFree r]
    exact hrow r x
  exact (ising_delta_clue J hd hc g q f hδ hmax).trans
    (min_le_min_left 1 (mul_le_mul_of_nonneg_left hNorm hδ))

theorem regular_ball_strict_vanishing (b : ℕ) (hb : 1 ≤ b) (β : ℝ) (hβ : 0 ≤ β)
    (hFree : BallTwoPoint b β hβ) (hSub : Real.tanh β * Real.sqrt b < 1)
    (hd : ∀ r, DSS (ballInteraction b r β hβ))
    (hc : ∀ r, MonotoneBoundaryCoupling (ballInteraction b r β hβ))
    (B : ∀ r, Finset (RegularBall b r)) (η : ∀ r, Config (RegularBall b r))
    (g : ∀ r, RegularBall b r → ℝ) (q : ∀ r, Law (Finset (RegularBall b r)))
    (f : ∀ r, State (B r) (η r) → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ r, 0 ≤ δ r) (hmax : ∀ r x, reveal (q r) x ≤ δ r) :
    Tendsto (fun r ↦ jointClue (gibbs (ballInteraction b r β hβ) (g r) (B r) (η r))
      (q r) (f r)) atTop (𝓝 0) := by
  have hLim : Tendsto (fun r ↦ δ r * ballStrictBound b (Real.tanh β)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul (tendsto_const_nhds (x := ballStrictBound b (Real.tanh β)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · apply Eventually.of_forall
    intro r
    apply (q r).mean_nonneg
    intro U
    apply div_nonneg _ (variance_nonneg _ _)
    apply Law.mean_nonneg
    intro s
    exact sq_nonneg _
  · exact Eventually.of_forall fun r ↦
      (regular_ball_strict_clue b r hb β hβ hFree hSub (hd r) (hc r) (g r) (q r) (f r)
        (hn r) (hmax r)).trans (min_le_right _ _)

end Ising
