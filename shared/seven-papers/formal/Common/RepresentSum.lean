import Common.Represent
import Mathlib.LinearAlgebra.Pi

namespace Journal.Forests.Representation

open Module BigOperators

variable {I E V : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
  [AddCommGroup V] [Module ℚ V]

def slice (X : Finset (I × E)) (i : I) : Finset E :=
  Finset.univ.filter (fun e => (i, e) ∈ X)

omit [Fintype I] in
theorem mem_slice {X : Finset (I × E)} {i : I} {e : E} :
    e ∈ slice X i ↔ (i, e) ∈ X := by simp [slice]

def sumColumn (v : I → E → V) (e : I × E) : I → V :=
  Pi.single e.1 (v e.1 e.2)

private def piSubmoduleEquiv (S : I → Submodule ℚ V) :
    ((i : I) → S i) ≃ₗ[ℚ] (Submodule.pi Set.univ S) where
  toFun x := ⟨fun i => (x i : V), fun i _ => (x i).property⟩
  invFun x := fun i => ⟨x.val i, x.property i trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite direct sum is represented by placing each old column in its own
block of row coordinates. The ranks of the selected block slices add. -/
theorem columnRank_directSum (v : I → E → V) (X : Finset (I × E)) :
    columnRank (sumColumn v) X = ∑ i : I, columnRank (v i) (slice X i) := by
  let S (i : I) := Submodule.span ℚ (Set.range (fun e : slice X i => v i e))
  have hspan : Submodule.span ℚ (Set.range (fun e : X => sumColumn v e)) = Submodule.pi Set.univ S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨i, e⟩, he⟩, rfl⟩
      intro j _
      by_cases hj : j = i
      · subst j
        simpa [sumColumn] using (Submodule.subset_span (R := ℚ)
          (s := Set.range (fun e' : slice X i => v i e')) ⟨⟨e, mem_slice.mpr he⟩, rfl⟩)
      · simp [sumColumn, hj]
    · rw [← Submodule.iSup_map_single]
      apply iSup_le
      intro i
      change Submodule.map (LinearMap.single ℚ (fun _ : I => V) i)
        (Submodule.span ℚ (Set.range (fun e : slice X i => v i e))) ≤ _
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨(i, e.val), mem_slice.mp e.property⟩, rfl⟩
  let (i : I) : Module.Finite ℚ (S i) := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  rw [columnRank, hspan, ← (piSubmoduleEquiv S).finrank_eq, Module.finrank_pi_fintype]
  rfl

omit [Fintype I] [Fintype E] [DecidableEq E] [Module ℚ V] in
theorem sumColumn_ne_zero (v : I → E → V) (h : ∀ i e, v i e ≠ 0) (e : I × E) :
    sumColumn v e ≠ 0 := by
  intro he
  apply h e.1 e.2
  simpa [sumColumn] using congrFun he e.1

#print axioms columnRank_directSum

end Journal.Forests.Representation
