import SS3.Flat
import SS3.Contract
import Mathlib.GroupTheory.Coset.Card

open Set Journal.Weights
open scoped Classical Matroid

namespace SS3

variable {E G Q : Type*} [Finite E] [AddCommGroup G] [AddCommGroup Q]

/-- The adjusted contraction rank bounds the rank of each fine fibre. -/
theorem rank_le_ceiling (M : Matroid E) (W : E → Set G) (hs : Saturated M W)
    (e : E) (he : M.IsNonloop e) (q : G →+ Q) (g : G) :
    rk M (fibre W g) ≤
      rk (M ／ ({e} : Set E)) (fibre (project q W) (q g)) +
        (if q g ∈ q '' W e then 1 else 0) := by
  let X := fibre W g
  let Y := fibre (project q W) (q g)
  have hXY : X ⊆ Y := fun x hx ↦ ⟨g, hx, rfl⟩
  have hmono : rk M (insert e X) ≤ rk (M ／ ({e} : Set E)) Y + 1 := by
    rw [rk_contract_add M e he Y]
    exact rk_mono M (Set.insert_subset_insert hXY)
  by_cases hq : q g ∈ q '' W e
  · rw [ite_eq_left hq]
    exact (rk_mono M (Set.subset_insert e X)).trans hmono
  · have hcl : e ∉ M.closure X := fun h ↦
      hq ⟨g, (saturated_closure M W hs e he.mem_ground g).mp h, rfl⟩
    rw [rk_insert_step M e he.mem_ground X, ite_eq_right hcl] at hmono
    rw [ite_eq_right hq, Nat.add_zero]
    exact Nat.le_of_add_le_add_right hmono

/-- The coarse rank exceeds the adjusted contraction rank by one exactly when
the coarse fibre spans `e` and omits it. -/
theorem coarse_rank_eq_ceiling_add (M : Matroid E) (W : E → Set G)
    (e : E) (he : M.IsNonloop e) (q : G →+ Q) (a : Q) :
    rk M (fibre (project q W) a) =
      (rk (M ／ ({e} : Set E)) (fibre (project q W) a) +
        (if a ∈ q '' W e then 1 else 0)) +
      (if e ∈ M.closure (fibre (project q W) a) ∧ a ∉ q '' W e then 1 else 0) := by
  set X := fibre (project q W) a
  have h := (rk_contract_add M e he X).trans (rk_insert_step M e he.mem_ground X)
  by_cases ha : a ∈ q '' W e
  · have hcl : e ∈ M.closure X := M.mem_closure_of_mem' (show e ∈ X from ha) he.mem_ground
    simpa [ha, hcl] using h.symm
  · by_cases hcl : e ∈ M.closure X <;> simpa [ha, hcl] using h.symm

end SS3
