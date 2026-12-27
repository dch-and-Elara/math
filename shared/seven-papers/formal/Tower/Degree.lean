import Tower.QuadraticField
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Seven.Radicals
open IntermediateField Module
variable {L : Type} [Field L] [Algebra ℚ L]
noncomputable section

def level (r : ℕ → L) : ℕ → IntermediateField ℚ L
  | 0 => ⊥
  | n+1 => ext (level r n) (r n)

theorem chain (r : ℕ → L) : Monotone (level r) :=
  monotone_nat_of_le_succ (fun n => by rw [level]; exact below _ _)

theorem mem_level (r : ℕ → L) {i n : ℕ} (h : i < n) : r i ∈ level r n :=
  chain r h (by rw [level]; exact root _ _)

def Private (a : ℕ → ℚ) : Prop := ∀ n, ∃ p : ℕ, Nat.Prime p ∧ padicValRat p (a n) = 1 ∧
    ∀ i < n, padicValRat p (a i) = 0

variable (a : ℕ → ℚ) (r : ℕ → L)

def NoOdd (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → (∀ i < n, padicValRat p (a i) = 0) →
    ∀ (x : L), x ∈ level r n → ∀ q : ℚ, x^2 = algebraMap ℚ L q → Even (padicValRat p q)

lemma odd_excludes (h : Private a) (roots : ∀ i, r i ^ 2 = algebraMap ℚ L (a i))
    {n : ℕ} (hn : NoOdd a r n) : r n ∉ level r n := by
  obtain ⟨p,hp,h1,h0⟩ := h n
  intro hi
  have hh := hn p hp h0 _ hi _ (roots n)
  rw [h1] at hh
  exact Int.not_even_one hh

lemma valuation (h : Private a) (roots : ∀ i, r i ^ 2 = algebraMap ℚ L (a i))
    (n : ℕ) : NoOdd a r n := by
  induction n with
  | zero =>
    intro p hp _ x hx q he
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [← map_pow] at he
    rw [← (algebraMap ℚ L).injective he, padicValRat.pow]
    exact ⟨_, by rw [Nat.cast_ofNat,two_mul]⟩
  | succ n ih =>
    intro p hp h0 x hx q he
    let _ : Fact p.Prime := ⟨hp⟩
    have hv : (r n)^2 ∈ level r n := by rw [roots]; exact (level r n).algebraMap_mem _
    have hq : x^2 ∈ level r n := by rw [he]; exact (level r n).algebraMap_mem _
    have hi := ih p hp (fun i lt => h0 i (by omega))
    rcases descend hv (odd_excludes a r h roots ih) hx hq with lo|lo
    · exact hi x lo q he
    · by_cases eq : q = 0
      · simp [eq]
      obtain ⟨ℓ,_,hℓ,_⟩ := h n
      have ha : a n ≠ 0 := by intro h'; simp [h'] at hℓ
      have hh := hi (x*r n) lo (q*a n) (by rw [mul_pow,he,roots,map_mul])
      rwa [padicValRat.mul eq ha,h0 n (by omega),add_zero] at hh

theorem degree (h : Private a) (roots : ∀ i, r i ^ 2 = algebraMap ℚ L (a i))
    (n : ℕ) : finrank ℚ (level r n) = 2^n := by
  induction n with
  | zero => exact IntermediateField.finrank_bot
  | succ n ih =>
    have : FiniteDimensional ℚ (level r n) := Module.finite_of_finrank_pos (by rw [ih]; positivity)
    have hv : r n^2 ∈ level r n := by rw [roots]; exact (level r n).algebraMap_mem _
    rw [level,doubles hv (odd_excludes a r h roots (valuation a r h roots n)),ih,pow_succ,mul_two]

end
#print axioms degree
end Seven.Radicals
