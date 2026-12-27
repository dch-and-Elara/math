import Affine.Alignment
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Finset

namespace Affine

set_option linter.unusedSectionVars false

variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]

noncomputable def profile (F : Cube ι → ω → ℝ) (d : ω → Cube ι) (y : Cube ι) : ℝ :=
  𝔼 w, F (y + d w) w

theorem convex_pair {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {a b l u : ℝ} (hl : l ≤ a) (hu : a ≤ u) (h : a + b = l + u) :
    φ a + φ b ≤ φ l + φ u := by
  by_cases e : u = l
  · have ea : a = l := by linarith
    have eb : b = l := by linarith
    simp [ea, eb, e]
  have hd : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) (Ne.symm e))
  let t := (a - l) / (u - l)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hden : t * (u - l) = a - l := div_mul_cancel₀ _ hd.ne'
  have ha : (1 - t) • l + t • u = a := by simp only [smul_eq_mul]; linarith
  have hb : t • l + (1 - t) • u = b := by simp only [smul_eq_mul]; linarith
  have h₁ := hφ.2 (Set.mem_univ l) (Set.mem_univ u) (sub_nonneg.mpr ht1) ht0
    (show 1 - t + t = 1 by ring)
  have h₂ := hφ.2 (Set.mem_univ l) (Set.mem_univ u) ht0 (sub_nonneg.mpr ht1)
    (show t + (1 - t) = 1 by ring)
  rw [ha] at h₁
  rw [hb] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

theorem pointwise_pair (F : Cube ι → ω → ℝ)
    (d : ω → Cube ι) (i : ι) (hF : ∀ y w, y i = 0 → F y w ≤ F (y + axis i) w) (hd : ∀ w j, j ≠ i → d w j = 0)
    (y : Cube ι) (hy : y i = 0) :
    profile F 0 y ≤ profile F d y ∧ profile F d y ≤ profile F 0 (y + axis i) ∧
      profile F d y + profile F d (y + axis i) =
        profile F 0 y + profile F 0 (y + axis i) := by
  have hd' (w : ω) : d w = 0 ∨ d w = axis i := by
    rcases bit_cases (d w i) with e | e
    · left
      funext j
      by_cases h : j = i
      · subst j; exact e
      · exact hd w j h
    · right
      funext j
      by_cases h : j = i
      · subst j; simpa using e
      · simp [hd w j h, h]
  refine ⟨?_, ?_, ?_⟩
  · apply expect_le_expect
    intro w _
    rcases hd' w with h | h
    · simp [h]
    · simpa [h] using hF y w hy
  · apply expect_le_expect
    intro w _
    rcases hd' w with h | h
    · simpa [h] using hF y w hy
    · simp [h]
  · simp only [profile, ← expect_add_distrib]
    apply expect_congr rfl
    intro w _
    rcases hd' w with h | h
    · simp [h]
    · simp only [h, flip_twice, Pi.zero_apply, add_zero]
      exact add_comm _ _

theorem profile_single_rearrange (F : Cube ι → ω → ℝ)
    (d : ω → Cube ι) (i : ι) (hF : ∀ y w, y i = 0 → F y w ≤ F (y + axis i) w) (hd : ∀ w j, j ≠ i → d w j = 0)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    (𝔼 y, φ (profile F d y)) ≤ 𝔼 y, φ (profile F 0 y) := by
  have hp (y : Cube ι) (hy : y i = 0) :
      φ (profile F d y) + φ (profile F d (y + axis i)) ≤
      φ (profile F 0 y) + φ (profile F 0 (y + axis i)) := by
    obtain ⟨hl, hu, hs⟩ := pointwise_pair F d i hF hd y hy
    exact convex_pair hφ hl hu hs
  have hpair (y : Cube ι) :
      φ (profile F d y) + φ (profile F d (y + axis i)) ≤
      φ (profile F 0 y) + φ (profile F 0 (y + axis i)) := by
    rcases bit_cases (y i) with hy | hy
    · exact hp y hy
    · have hh := hp (y + axis i) (by simp [hy, show (1 : Bit) + 1 = 0 by decide])
      rw [flip_twice, add_comm (φ (profile F d (y + axis i))),
        add_comm (φ (profile F 0 (y + axis i)))] at hh
      exact hh
  have h := expect_le_expect (s := (univ : Finset (Cube ι))) (fun y _ => hpair y)
  have he (d' : ω → Cube ι) : (𝔼 y, φ (profile F d' (y + axis i))) =
      𝔼 y, φ (profile F d' y) := Fintype.expect_equiv (flip i) _ _ (fun _ => rfl)
  rw [expect_add_distrib, expect_add_distrib, he d, he 0] at h
  linarith

def shiftOn (S : Finset ι) (d : ω → Cube ι) : ω → Cube ι :=
  fun w j => if j ∈ S then d w j else 0

theorem profile_rearrange (F : Cube ι → ω → ℝ) (hF : ∀ w, IsIncreasing (fun y => F y w))
    (d : ω → Cube ι) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    (𝔼 y, φ (profile F d y)) ≤ 𝔼 y, φ (profile F 0 y) := by
  classical
  have step (S : Finset ι) : (𝔼 y, φ (profile F (shiftOn S d) y)) ≤ 𝔼 y, φ (profile F 0 y) := by
    induction S using Finset.induction_on with
    | empty =>
      have hz : shiftOn ∅ d = 0 := by funext w j; simp [shiftOn]
      rw [hz]
    | @insert i S hi ih =>
      let G (y : Cube ι) (w : ω) := F (y + shiftOn S d w) w
      let q (w : ω) := shiftOn {i} d w
      have hG (y : Cube ι) (w : ω) (hy : y i = 0) : G y w ≤ G (y + axis i) w := by
        have h := hF w (y + shiftOn S d w) i (by simp [shiftOn, hi, hy])
        change F (y + shiftOn S d w) w ≤ F (y + axis i + shiftOn S d w) w
        rwa [add_right_comm]
      have hs (w : ω) : shiftOn (insert i S) d w = q w + shiftOn S d w := by
        funext j
        by_cases hji : j = i
        · subst j; simp [q, shiftOn, hi]
        · by_cases hj : j ∈ S <;> simp [q, shiftOn, hji, hj]
      have ha : profile F (shiftOn (insert i S) d) = profile G q := by
        funext y
        simp [profile, G, hs, add_assoc]
      have hb : profile G 0 = profile F (shiftOn S d) := by
        funext y
        simp [profile, G]
      rw [ha]
      apply (profile_single_rearrange G q i hG (fun w j h => by simp [q, shiftOn, h]) φ hφ).trans
      rwa [hb]
  have he : shiftOn univ d = d := by funext w i; simp [shiftOn]
  simpa [he] using step univ

end Affine


