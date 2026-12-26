import Extension.LinearDual
import Extension.Bridge

open scoped Matroid

namespace SS3

/-- Contraction preserves representability over the same field. -/
theorem LinearModel.contract {E K : Type*} [Field K] [Finite E] {M : Matroid E}
    (h : LinearModel M K) (C : Set E) : LinearModel (M ／ C) K := by
  rw [← Matroid.dual_delete_dual, Matroid.delete_eq_restrict]
  exact (h.dual.restrict _).dual

end SS3
