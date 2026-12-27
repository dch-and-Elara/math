import Characters.Sums
import Characters.Pairings
import Tower.Layer

/-! An adapter for the existing height proof. The summed composite is supplied
by the integral trace calculation in `Characters.Sums`. -/

namespace Seven.Characters

open Seven.Tower.Height

variable {T C : Type} [AddCommGroup T] [AddCommGroup C] {n : ℕ}

def transferOfTraces (norms : T →+ High × C) (res : High × C →+ T)
    (W : TraceWitness n norms res) (labels : V →+ T) (ev : T →+ V)
    (elementary : ∀ c : C, c+c=0)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (adjoint : ∀ t, halfBits (norms t).1 = adj (ev t))
    (independent : Function.Injective labels)
    (separates : ∀ u, (∀ t, Seven.Tower.Height.dot u (ev t) = 0) → labels u = 0) :
    Transfer n T C where
  norms := norms
  res := res
  labels := labels
  ev := ev
  elementary := elementary
  composite := W.composite
  restrictions := restrictions
  adjoint := adjoint
  independent := independent
  separates := separates

/-- The existing group-theoretic height conclusions with the composite derived
from per-character signed trace and restriction assembly. -/
theorem height_of_character_traces (norms : T →+ High × C) (res : High × C →+ T)
    (W : TraceWitness n norms res) (labels : V →+ T) (ev : T →+ V)
    (elementary : ∀ c : C, c+c=0)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (adjoint : ∀ t, halfBits (norms t).1 = adj (ev t))
    (independent : Function.Injective labels)
    (separates : ∀ u, (∀ t, Seven.Tower.Height.dot u (ev t) = 0) → labels u = 0) :
    (∀ t : T, (2^(n+2) : ℕ) • t = 0) ∧
    (∃ t : T, addOrderOf t = 2^(n+2)) ∧
    Nonempty ((nsmulAddMonoidHom (α := T) (2^(n+1))).range ≃+
      (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit)) := by
  let D := transferOfTraces norms res W labels ev elementary restrictions adjoint independent separates
  exact ⟨killed D, exact_order D, ⟨topEquiv D⟩⟩

/-- The same conclusions when the adjoint and separation fields are supplied
by the underlying pairing identities and three basis evaluations. -/
theorem height_of_character_traces_and_pairings {P : Type} [AddCommGroup P]
    (norms : T →+ High × C) (res : High × C →+ T)
    (W : TraceWitness n norms res) (labels : V →+ T) (ev : T →+ V)
    (elementary : ∀ c : C, c+c=0)
    (restrictions : ∀ w, res (encode w,0) = labels (merge w))
    (independent : Function.Injective labels)
    (source : (High × C) →+ (High × C) →+ P) (target : T →+ T →+ P)
    (inc : Seven.Tower.Height.Bit →+ P) (hi : Function.Injective inc)
    (source_doubled : ∀ w s, source (encode w, 0) s =
      inc (doubledPair w (halfBits s.1)))
    (adjointness : ∀ s t, source s (norms t) = target (res s) t)
    (leftNondegenerate : ∀ t₀, (∀ t, target t₀ t = 0) → t₀ = 0)
    (h₁ : ∀ t, target (labels (1,0,0)) t = inc (ev t).1)
    (h₂ : ∀ t, target (labels (0,1,0)) t = inc (ev t).2.1)
    (h₃ : ∀ t, target (labels (0,0,1)) t = inc (ev t).2.2) :
    (∀ t : T, (2^(n+2) : ℕ) • t = 0) ∧
    (∃ t : T, addOrderOf t = 2^(n+2)) ∧
    Nonempty ((nsmulAddMonoidHom (α := T) (2^(n+1))).range ≃+
      (Seven.Tower.Height.Bit × Seven.Tower.Height.Bit)) := by
  have eval := label_eval_of_basis target inc labels ev h₁ h₂ h₃
  exact height_of_character_traces norms res W labels ev elementary restrictions
    (height_adjoint_of_pairings norms res labels ev source target inc hi source_doubled
      adjointness restrictions eval)
    independent (separates_of_label_pairing target inc labels ev eval leftNondegenerate)

end Seven.Characters
