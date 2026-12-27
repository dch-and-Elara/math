import Characters.Table
import Tower.Height
import Mathlib.Tactic.Ring

/-! Algebraic consequences of the source and target pairing tests at the
three duplicated labels. Pairings may take values in a general additive
group, with an explicitly embedded order-two value group. -/

namespace Seven.Characters

open Seven.Tower.Height in
private def bitMultiple (a : Bit) (u : V) : V := if a = 0 then 0 else u

section
open Seven.Tower.Height

private theorem label_coordinates (u : V) :
    bitMultiple u.1 (1,0,0) + bitMultiple u.2.1 (0,1,0) +
      bitMultiple u.2.2 (0,0,1) = u := by
  obtain ⟨a,b,c⟩ := u
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> decide

variable {T P : Type} [AddCommGroup T] [AddCommGroup P]

/-- The evaluations at three basis labels give all order-two label evaluations. -/
theorem label_eval_of_basis (pair : T →+ T →+ P) (inc : Seven.Tower.Height.Bit →+ P)
    (labels : V →+ T) (ev : T →+ V)
    (h₁ : ∀ t, pair (labels (1,0,0)) t = inc (ev t).1)
    (h₂ : ∀ t, pair (labels (0,1,0)) t = inc (ev t).2.1)
    (h₃ : ∀ t, pair (labels (0,0,1)) t = inc (ev t).2.2) (u : V) (t : T) :
    pair (labels u) t = inc (Seven.Tower.Height.dot u (ev t)) := by
  have hmul (a : Seven.Tower.Height.Bit) (x : V) (b : Seven.Tower.Height.Bit)
      (hx : pair (labels x) t = inc b) :
      pair (labels (bitMultiple a x)) t = inc (a*b) := by
    rcases bit_cases a with rfl | rfl
    · simp [bitMultiple]
    · simpa [bitMultiple] using hx
  calc
    _ = pair (labels (bitMultiple u.1 (1,0,0) + bitMultiple u.2.1 (0,1,0) +
        bitMultiple u.2.2 (0,0,1))) t :=
      congrArg (fun w ↦ pair (labels w) t) (label_coordinates u).symm
    _ = _ := by
      simp only [map_add, AddMonoidHom.add_apply, hmul _ _ _ (h₁ t),
        hmul _ _ _ (h₂ t), hmul _ _ _ (h₃ t), Seven.Tower.Height.dot]

/-- Left nondegeneracy is needed only on the image of the label map. -/
theorem separates_of_label_pairing (pair : T →+ T →+ P)
    (inc : Seven.Tower.Height.Bit →+ P) (labels : V →+ T) (ev : T →+ V)
    (eval : ∀ u t, pair (labels u) t = inc (Seven.Tower.Height.dot u (ev t)))
    (leftNondegenerate : ∀ t₀, (∀ t, pair t₀ t = 0) → t₀ = 0) :
    ∀ u, (∀ t, Seven.Tower.Height.dot u (ev t) = 0) → labels u = 0 := by
  intro u hu
  apply leftNondegenerate
  intro t
  rw [eval, hu, map_zero]

/-- For a nondegenerate target pairing, independent labels are equivalent to
the absence of a nonzero label coordinate annihilated by all evaluations. -/
theorem label_independent_iff_separating_evaluations (pair : T →+ T →+ P)
    (inc : Seven.Tower.Height.Bit →+ P) (hi : Function.Injective inc)
    (labels : V →+ T) (ev : T →+ V)
    (eval : ∀ u t, pair (labels u) t = inc (Seven.Tower.Height.dot u (ev t)))
    (leftNondegenerate : ∀ t₀, (∀ t, pair t₀ t = 0) → t₀ = 0) :
    Function.Injective labels ↔ ∀ u, (∀ t, Seven.Tower.Height.dot u (ev t) = 0) → u = 0 := by
  constructor
  · intro hinj u hu
    apply hinj
    rw [separates_of_label_pairing pair inc labels ev eval leftNondegenerate u hu, map_zero]
  · intro h u v huv
    apply sub_eq_zero.mp
    apply h
    intro t
    apply hi
    rw [← eval, map_sub, huv, sub_self, map_zero, AddMonoidHom.zero_apply, map_zero]

/-- In the doubled source, each pair is the standard alternating plane. -/
abbrev HalfCoordinates := (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
    (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) ×
    (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit)

def planePair (x y : Seven.Tower.Height.Bit × Seven.Tower.Height.Bit) :
    Seven.Tower.Height.Bit := x.1*y.2 + x.2*y.1

def doubledPair (x y : HalfCoordinates) : Seven.Tower.Height.Bit :=
  planePair x.1 y.1 + planePair x.2.1 y.2.1 + planePair x.2.2 y.2.2

/-- The half-coordinate adjoint is the transpose of label merging with respect
to the alternating source form and the coordinate target evaluations. -/
theorem merge_pair_adjoint (w : HalfCoordinates) (u : V) :
    doubledPair w (adj u) = Seven.Tower.Height.dot (merge w) u := by
  unfold doubledPair planePair adj merge Seven.Tower.Height.dot
  dsimp only
  ring

theorem doubledPair_right_separates {x y : HalfCoordinates}
    (h : ∀ w, doubledPair w x = doubledPair w y) : x = y := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · simpa [doubledPair, planePair] using h ((0,1),(0,0),(0,0))
  · simpa [doubledPair, planePair] using h ((1,0),(0,0),(0,0))
  · simpa [doubledPair, planePair] using h ((0,0),(0,1),(0,0))
  · simpa [doubledPair, planePair] using h ((0,0),(1,0),(0,0))
  · simpa [doubledPair, planePair] using h ((0,0),(0,0),(0,1))
  · simpa [doubledPair, planePair] using h ((0,0),(0,0),(1,0))

variable {C : Type} [AddCommGroup C]

/-- Derive the `Height.Transfer.adjoint` field from adjointness of the actual
additive pairings and the coordinate identification of the doubled source. -/
theorem height_adjoint_of_pairings
    (norms : T →+ High × C) (res : High × C →+ T)
    (labels : V →+ T) (ev : T →+ V)
    (source : (High × C) →+ (High × C) →+ P) (target : T →+ T →+ P)
    (inc : Seven.Tower.Height.Bit →+ P) (hi : Function.Injective inc)
    (source_doubled : ∀ w s, source (encode w, 0) s =
      inc (doubledPair w (halfBits s.1)))
    (adjointness : ∀ s t, source s (norms t) = target (res s) t)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (eval : ∀ u t, target (labels u) t = inc (Seven.Tower.Height.dot u (ev t))) :
    ∀ t, halfBits (norms t).1 = adj (ev t) := by
  intro t
  apply doubledPair_right_separates
  intro w
  apply hi
  rw [← source_doubled, adjointness, restrictions, eval, merge_pair_adjoint]

end
end Seven.Characters
