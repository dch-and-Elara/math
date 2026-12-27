import Tower.Fields
import Mathlib.Data.Rat.Sqrt

namespace Seven.Tower.Primes.Data
open Seven.Radicals

variable (D : Data)

/-- Descending a small squareclass. At every step after the first,
a place above 796 divides the new radicand just once and none of the
earlier ones. It rules out the second alternative of quadratic descent. -/
theorem small_square (avoid : ¬ D.good 85121) {q : ℚ}
    (small : ∀ p : ℕ, 797 ≤ p → p.Prime → padicValRat p q = 0)
    (n : ℕ) (x : L) (hx : x ∈ D.K n) (he : x^2 = algebraMap ℚ L q) :
    IsSquare q ∨ IsSquare (q * (-79)) := by
  have base : ∀ (w : L) (t : ℚ), w ∈ D.K 0 → w^2 = algebraMap ℚ L t → IsSquare t := by
    intro w t hw ht
    obtain ⟨u,rfl⟩ := IntermediateField.mem_bot.mp hw
    rw [← map_pow] at ht
    exact ⟨u,by rw [← sq, (algebraMap ℚ L).injective ht]⟩
  by_cases hz : q = 0
  · left; simp [hz]
  induction n generalizing x with
  | zero => exact .inl (base x q hx he)
  | succ n ih =>
    have hr : D.radical n ^ 2 ∈ D.K n := by rw [D.sq_radical]; exact (D.K n).algebraMap_mem _
    have ht : x^2 ∈ D.K n := by rw [he]; exact (D.K n).algebraMap_mem _
    rcases descend hr ((D.tower avoid).2.2.1 n).1 hx ht with h|h
    · exact ih x h he
    have hq : (x * D.radical n)^2 = algebraMap ℚ L (q * D.radicand n) := by
      rw [mul_pow, he, D.sq_radical, map_mul]
    by_cases hn : n = 0
    · subst n; exact .inr (base _ _ h hq)
    obtain ⟨p,le,hp,h1,h0⟩ := D.private_large avoid n (Nat.pos_of_ne_zero hn)
    let _ : Fact p.Prime := ⟨hp⟩
    have hne : D.radicand n ≠ 0 := by intro e; simp [e] at h1
    have bad := valuation _ _ (D.private_places avoid) D.sq_radical n p hp h0 _ h _ hq
    rw [padicValRat.mul hz hne, small p le hp, h1, zero_add] at bad
    exact (Int.not_even_one bad).elim

def label (a b c d : Bool) : ℚ :=
  (if a then 19 else 1) * (if b then 79 else 1) *
  (if c then 3 else 1) * (if d then -71 else 1)

lemma small_label (a b c d : Bool) (p : ℕ) (le : 797 ≤ p) (hp : p.Prime) :
    padicValRat p (label a b c d) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h19 := unit_at hp (show Nat.Prime 19 by norm_num) (by omega)
  have h79 := unit_at hp (show Nat.Prime 79 by norm_num) (by omega)
  have h3 := unit_at hp (show Nat.Prime 3 by norm_num) (by omega)
  have h71 := unit_at hp (show Nat.Prime 71 by norm_num) (by omega)
  norm_num at h19 h79 h3 h71
  have cases' (t : Bool) (u : ℚ) (hu : u ≠ 0) (h : padicValRat p u = 0) :
      (if t then u else 1) ≠ 0 ∧ padicValRat p (if t then u else 1) = 0 := by
    cases t <;> simp [hu,h]
  have prod {u v : ℚ} (h : u ≠ 0 ∧ padicValRat p u = 0)
      (g : v ≠ 0 ∧ padicValRat p v = 0) : u*v ≠ 0 ∧ padicValRat p (u*v) = 0 :=
    ⟨mul_ne_zero h.1 g.1, by rw [padicValRat.mul h.1 g.1,h.2,g.2,zero_add]⟩
  exact (prod (prod (prod (cases' a 19 (by decide) h19) (cases' b 79 (by decide) h79))
    (cases' c 3 (by decide) h3)) (cases' d (-71) (by decide) (by rw [padicValRat.neg,h71]))).2

set_option maxHeartbeats 1000000 in
theorem independent_classes (avoid : ¬ D.good 85121) (n : ℕ) (a b c d : Bool)
    (h : IsSquare (algebraMap ℚ (D.K n) (label a b c d))) :
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  obtain ⟨x,hx⟩ := h
  have e : (x.val : L)^2 = algebraMap ℚ L (label a b c d) := by
    rw [sq]; exact (congrArg Subtype.val hx).symm
  have t := D.small_square avoid (small_label a b c d) n x.val x.property e
  revert t
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem branch_norm (avoid : ¬ D.good 85121) (n : ℕ) :
    ¬ IsSquare (-71 : D.K n) := by
  intro he
  have h := D.independent_classes avoid n false false false true (by simpa [label] using he)
  exact Bool.noConfusion h.2.2.2

#print axioms independent_classes
#print axioms branch_norm
end Seven.Tower.Primes.Data
