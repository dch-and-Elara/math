import Tower.CurveLevels

namespace Seven.Tower.Curves
open Seven.Tower.Norm Seven.Tower.Jacobian Seven.Tower.RationalSites Seven.Characters
open Seven.Tower.Primes
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
  {B : SignAction.FieldInputs N} {F : Uniform.PrimeFamily B} {m : ℕ}

abbrev line (D : Data) (m : ℕ) (a : Cube (m+2)) :=
  (geometric.line (signature D (m+2)) a).Classes

/-- Duality modulo the divisible groups is used only when finiteness of
the actual 2-primary groups is already known. -/
def CT (D : Data) (m : ℕ) : Prop :=
  (∀ a, Finite (line D m a)) → Finite (top D (m+2)) →
    Nonempty (PairData (parts D (m+2)))

theorem finite (A : Rational F m) (T : Quadratic F.D m) :
    (∀ a, Finite (line F.D m a)) ∧ Finite (top F.D (m+2)) := by
  let C := RationalSites.compare F.D geometric F.avoid m
  have s : ∀ p, F.D.good p → Signs p := fun p hp => (F.arithmetic p hp).1
  have H := realize A T
  constructor
  · intro a
    have h : Finite (Sh F.D 0 (F.D.twist a)) :=
      Nat.finite_of_card_ne_zero (((H.inputs F.avoid s).character F.D a).card.trans_ne (by positivity))
    exact Finite.of_equiv _ (C.line a).toEquiv
  · have h : Finite (Sh F.D (m+2) 1) := (H.uniform F.avoid s m le_rfl).2.2.2.1
    exact Finite.of_equiv _ C.top.toEquiv

theorem atHeight (A : Rational F m) (T : Quadratic F.D m)
    (ct : CT F.D m) (H : TopInput A) : Conclusion F.D F.avoid m := by
  obtain ⟨s,t⟩ := finite A T
  obtain ⟨P⟩ := ct s t
  exact level A T P H

theorem unbounded {D : Data} {avoid : ¬ D.good 85121}
    (all : ∀ k, Conclusion D avoid k) (lower : ℕ) :
    ∃ (k : ℕ) (x : Sha2 D avoid (k+2)),
      Module.rank ℤ ↥(rationalOver (D.K (k+2))) = 0 ∧
      lower < addOrderOf x ∧ addOrderOf x = 4 * Module.finrank ℚ (D.K (k+2)) ∧
      x ∉ fromSubfields D (k+2) avoid := by
  obtain ⟨degree,rank,_,_,_,x,order,old⟩ := all lower
  refine ⟨lower,x,rank,?_,?_,old⟩
  · rw [order]
    exact lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.lt_two_pow_self)
  · rw [order,degree,show lower+4=lower+2+2 by omega,pow_add,mul_comm]
    rfl

end
#print axioms atHeight
#print axioms unbounded
end Seven.Tower.Curves
