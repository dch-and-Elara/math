import SS3.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace SS3

/-- A finite-dimensional column model of the rank function on all ambient subsets. -/
def LinearModel {E : Type*} (M : Matroid E) (K : Type*) [Field K] : Prop :=
  ∃ (n : ℕ) (v : E → Fin n → K), ∀ X : Set E,
    Module.finrank K (Submodule.span K (v '' X)) = rk M X

end SS3
