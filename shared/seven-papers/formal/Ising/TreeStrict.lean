import Ising.Schur

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1800000

def WordTree (b : ℕ) : ℕ → Type
  | 0 => PUnit
  | r+1 => PUnit ⊕ (Fin b × WordTree b r)

instance instFintypeWordTree (b : ℕ) : (r : ℕ) → Fintype (WordTree b r)
  | 0 => inferInstanceAs (Fintype PUnit)
  | r+1 => by
    letI := instFintypeWordTree b r
    exact inferInstanceAs (Fintype (PUnit ⊕ (Fin b × WordTree b r)))

def wordDepth (b : ℕ) : (r : ℕ) → WordTree b r → ℕ
  | 0, _ => 0
  | _+1, Sum.inl _ => 0
  | r+1, Sum.inr (_, x) => wordDepth b r x + 1

def wordDist (b : ℕ) : (r : ℕ) → WordTree b r → WordTree b r → ℕ
  | 0, _, _ => 0
  | _+1, Sum.inl _, Sum.inl _ => 0
  | r+1, Sum.inl _, Sum.inr (_, y) => wordDepth b r y + 1
  | r+1, Sum.inr (_, x), Sum.inl _ => wordDepth b r x + 1
  | r+1, Sum.inr (i, x), Sum.inr (j, y) =>
    if i = j then wordDist b r x y else (wordDepth b r x+1) + (wordDepth b r y+1)

noncomputable def wordDown (b r : ℕ) (u : ℝ) : ℝ :=
  ∑ y : WordTree b r, u ^ wordDepth b r y

noncomputable def wordRow (b r : ℕ) (θ α : ℝ) (x : WordTree b r) : ℝ :=
  ∑ y : WordTree b r, θ ^ wordDist b r x y * (α ^ wordDepth b r y / α ^ wordDepth b r x)

lemma wordDown_succ (b r : ℕ) (u : ℝ) :
    wordDown b (r+1) u = 1 + (b : ℝ) * u * wordDown b r u := by
  unfold wordDown
  change (∑ y : PUnit ⊕ (Fin b × WordTree b r), u ^ wordDepth b (r+1) y) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, wordDepth, pow_zero,
    Fintype.card_punit, Nat.cast_one, pow_succ, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma wordRow_root (b r : ℕ) (θ α : ℝ) (x : PUnit) :
    wordRow b (r+1) θ α (Sum.inl x) = wordDown b (r+1) (θ*α) := by
  unfold wordRow wordDown
  apply sum_congr rfl
  intro y _
  change PUnit ⊕ (Fin b × WordTree b r) at y
  cases y with
  | inl z => simp [wordDist, wordDepth, pow_zero]
  | inr z => rcases z with ⟨i, z⟩; simp [wordDist, wordDepth, mul_pow]

lemma wordRow_branch (b r : ℕ) (θ α : ℝ) (hα : 0 < α) (i : Fin b) (x : WordTree b r) :
    wordRow b (r+1) θ α (Sum.inr (i,x)) =
      wordRow b r θ α x + (θ/α)^(wordDepth b r x+1) *
        (1 + ((b-1 : ℕ) : ℝ) * (θ*α) * wordDown b r (θ*α)) := by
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
  have hCard : ((univ : Finset (Fin b)).erase i).card = b-1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  unfold wordRow
  change (∑ y : PUnit ⊕ (Fin b × WordTree b r), θ ^ wordDist b (r+1) (Sum.inr (i,x)) y *
    (α ^ wordDepth b (r+1) y / α ^ d)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [wordDist, wordDepth, pow_zero, Fintype.sum_unique]
  rw [show θ^(wordDepth b r x + 1) * (1 / α^d) = q^d from hRoot]
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hOffSum : (∑ j ∈ (univ : Finset (Fin b)).erase i, ∑ y : WordTree b r,
      θ ^ (if i = j then wordDist b r x y else d + (wordDepth b r y + 1)) *
        (α^(wordDepth b r y+1) / α^d)) =
        ((b-1 : ℕ) : ℝ) * (q^d * (wordDown b r u * u)) := by
    calc
      _ = ∑ j ∈ (univ : Finset (Fin b)).erase i, q^d * (wordDown b r u * u) := by
        apply sum_congr rfl
        intro j hj
        have hji := (mem_erase.mp hj).1
        simp only [ite_eq_right (Ne.symm hji), hOff, wordDown, mul_sum, sum_mul]
      _ = _ := by simp [sum_const, nsmul_eq_mul, hCard]
  rw [hOffSum]
  simp only [ite_true, hSame]
  change q^d + (((b-1 : ℕ) : ℝ) * (q^d * (wordDown b r u * u)) + _) =
    _ + q^d * (1 + ((b-1 : ℕ) : ℝ) * u * wordDown b r u)
  ring

/-- The deficit controls paths which exit this branch through its parent. -/
theorem word_row_with_parent (b r : ℕ) (hb : 1 ≤ b) (θ α : ℝ) (hθ : 0 ≤ θ) (hα : 0 < α)
    (hBalance : (b : ℝ) * α^2 = 1) (hSub : θ/α < 1) (x : WordTree b r) :
    wordRow b r θ α x + (θ/α)^(wordDepth b r x + 1) * (1/(1-θ/α)) ≤
      (1-θ^2)/(1-θ/α)^2 := by
  let q := θ/α
  let u := θ*α
  let A := 1/(1-q)
  let B := 1 + ((b-1 : ℕ) : ℝ) * u * A
  have hq : 0 ≤ q := div_nonneg hθ hα.le
  have hq1 : 0 < 1-q := sub_pos.mpr hSub
  have hu : 0 ≤ u := mul_nonneg hθ hα.le
  have hA : 1 + q * A = A := by dsimp [A]; field_simp; ring
  have hAn : 0 ≤ A := div_nonneg zero_le_one hq1.le
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hqu : (b : ℝ) * u = q := by
    dsimp [u, q]
    apply (eq_div_iff hα.ne').mpr
    calc
      _ = θ * ((b : ℝ) * α^2) := by ring
      _ = θ := by rw [hBalance, mul_one]
  have hDown n : wordDown b n u ≤ A := by
    induction n with
    | zero =>
      have h0 : wordDown b 0 u = 1 := by
        change (∑ _ : PUnit, u^0) = 1
        simp
      rw [h0, ← hA]
      linarith only [mul_nonneg hq hAn]
    | succ n ih =>
      rw [wordDown_succ, hqu, ← hA]
      gcongr
  have hr n (s : WordTree b n) :
      wordRow b n θ α s ≤ A + B*(q-q^(wordDepth b n s+1))/(1-q) := by
    induction n with
    | zero =>
      change (∑ _ : PUnit, θ^0*(α^0/α^0)) ≤ A + B*(q-q^(0+1))/(1-q)
      simp only [pow_zero, div_one, mul_one, Fintype.sum_unique, zero_add, pow_one,
        sub_self, mul_zero, zero_div, add_zero]
      linarith only [hA, mul_nonneg hq hAn]
    | succ n ih =>
      change PUnit ⊕ (Fin b × WordTree b n) at s
      cases s with
      | inl a =>
        rw [wordRow_root]
        simpa [wordDepth] using hDown (n+1)
      | inr s =>
        obtain ⟨i, y⟩ := s
        rw [wordRow_branch b n θ α hα i y]
        change _ ≤ A + B*(q-q^((wordDepth b n y+1)+1))/(1-q)
        have hpart : q^(wordDepth b n y+1) * (1 + ((b-1 : ℕ) : ℝ) * u * wordDown b n u) ≤
            q^(wordDepth b n y+1) * B := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
          dsimp only [B]
          gcongr
          exact hDown n
        refine (add_le_add (ih y) hpart).trans_eq ?_
        rw [pow_succ q (wordDepth b n y+1)]
        field_simp
        ring
  let t := q^(wordDepth b r x + 1)
  have ht : 0 ≤ t := pow_nonneg hq _
  calc
    _ ≤ A + B*(q-t)/(1-q) + B*(t*A) :=
      add_le_add (hr r x) (le_mul_of_one_le_left (mul_nonneg ht hAn) hB)
    _ = A + B*q/(1-q) := by unfold A; ring
    _ = _ := by
      have hbu : ((b-1 : ℕ) : ℝ) * u = q-u := by
        rw [Nat.cast_sub hb, Nat.cast_one, sub_mul, hqu, one_mul]
      have hθq : u*q = θ^2 := by
        dsimp [u, q]
        field_simp
      dsimp only [B]
      rw [hbu]
      change A + (1+(q-u)*A)*q/(1-q) = (1-θ^2)/(1-q)^2
      rw [← hθq]
      dsimp [A]
      field_simp
      ring

theorem word_row_subcritical (b r : ℕ) (hb : 1 ≤ b) (θ α : ℝ) (hθ : 0 ≤ θ) (hα : 0 < α)
    (hBalance : (b : ℝ) * α^2 = 1) (hSub : θ/α < 1) (x : WordTree b r) :
    wordRow b r θ α x ≤ (1-θ^2)/(1-θ/α)^2 := by
  have hn : 0 ≤ 1-θ/α := sub_nonneg.mpr hSub.le
  exact (le_add_of_nonneg_right (by positivity)).trans
    (word_row_with_parent b r hb θ α hθ hα hBalance hSub x)

/-- The distance kernel on any restriction of the finite word tree obeys the
strict-region ℓ² bound. The correlation identification is an explicit premise
on the underlying Gibbs system. -/
theorem ising_word_tree_strict {V : Type*} [Fintype V] [DecidableEq V]
    (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (b r : ℕ) (hb : 1 ≤ b) (θ : ℝ) (hθ : 0 ≤ θ) (hSub : θ * Real.sqrt b < 1)
    (e : V ↪ WordTree b r)
    (hK : ∀ x y, corr J x y = θ ^ wordDist b r (e x) (e y))
    {B : Finset V} {η : Config V} (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ) :
    jointClue (gibbs J g B η) q f ≤
      min 1 (δ * ((1-θ^2)/(1-θ * Real.sqrt b)^2)) := by
  classical
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  let α := (Real.sqrt (b : ℝ))⁻¹
  have hα : 0 < α := inv_pos.mpr (Real.sqrt_pos_of_pos hb')
  have hαb : (b : ℝ) * α^2 = 1 := by
    dsimp [α]
    rw [inv_pow, Real.sq_sqrt hb'.le, mul_inv_cancel₀ hb'.ne']
  have hqeq : θ/α = θ * Real.sqrt b := by simp [α, div_inv_eq_mul]
  let C := (1-θ^2)/(1-θ * Real.sqrt b)^2
  have hC : 0 ≤ C := by
    have hs : 1 ≤ Real.sqrt (b : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hb)
    have hθ' : θ ≤ 1 := (by simpa using mul_le_mul_of_nonneg_left hs hθ : θ ≤ θ * Real.sqrt b).trans hSub.le
    exact div_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hθ zero_le_one).mpr hθ' |>.trans_eq (one_pow _)))
      (sq_nonneg _)
  have hNorm : matrixNorm (correlationMatrix J) ≤ C := by
    apply corr_norm_le_weighted_rows J hc (fun x ↦ α^wordDepth b r (e x))
      (fun _ ↦ pow_pos hα _) hC
    intro x
    simp_rw [hK]
    calc
      _ ≤ wordRow b r θ α (e x) := by
        unfold wordRow
        let F y := θ ^ wordDist b r (e x) y * (α ^ wordDepth b r y / α ^ wordDepth b r (e x))
        change (∑ y, F (e y)) ≤ ∑ y, F y
        rw [← sum_map univ e F]
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro y _ _
        exact mul_nonneg (pow_nonneg hθ _) (div_nonneg (pow_nonneg hα.le _) (pow_nonneg hα.le _))
      _ ≤ _ := by
        simpa only [C, hqeq] using
          word_row_subcritical b r hb θ α hθ hα hαb (hqeq.symm ▸ hSub) (e x)
  exact (ising_delta_clue J hd hc g q f hδ hmax).trans
    (min_le_min_left 1 (mul_le_mul_of_nonneg_left hNorm hδ))

end Ising
