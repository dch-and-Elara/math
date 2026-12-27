import Tower.Layer
import Tower.Local
import Tower.Matrices
import Tower.Order
import Tower.Seed

namespace Seven.Tower
open Height Seven.Tower.Order
variable {T C : Type} [AddCommGroup T] [AddCommGroup C]

/-- Consequences of the transfer identities, elementary summands and the
quadratic norm-index formula. Instantiation on the Jacobian is separate. -/
theorem transfer_consequences (m : ℕ) (D : Transfer (m+2) T C) [Fintype T]
    (indexFormula : Fintype.card T =
      2 ^ ((∑ s ∈ (Finset.range m).powerset, packets s) + correction (m+2))) :
    (∀ t : T, (2^(m+4) : ℕ) • t = 0) ∧
    (∃ t : T, addOrderOf t = 2^(m+4)) ∧
    Nonempty ((nsmulAddMonoidHom (α := T) (2^(m+3))).range ≃+ (Bit × Bit)) ∧
    Fintype.card T = 2^((8*(m+2)-6)*2^m + 8) := by
  rw [order_formula] at indexFormula
  exact ⟨killed D, exact_order D, ⟨topEquiv D⟩, indexFormula⟩

#print axioms transfer_consequences
end Seven.Tower
