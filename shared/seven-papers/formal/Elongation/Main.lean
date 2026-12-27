import Elongation.Fractional

namespace Seven.Elongation
open Journal.Blocks

theorem theorem7_numbers {k t a b : ℕ} (hk : 2 ≤ k) (ht : 0 < t) :
    Fractional k t a b ((↑(3*k*t) : ℝ) / min (3*k*t : ℕ) (3*t + min a b)) ∧
    (Joint k t a b k ↔ t ≤ k*a + k*b/2) ∧
    (k*a + k*b/2 < t → Opt (Joint k t a b) (k+1) ∧
      Opt (Only k t a gNullity) k ∧ Opt (Only k t b hNullity) k) :=
  ⟨fractional_optimum hk ht, threshold hk, integer_optima hk⟩

#print axioms theorem7_numbers
end Seven.Elongation
