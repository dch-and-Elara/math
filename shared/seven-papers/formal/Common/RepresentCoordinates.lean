import Common.RepresentRow

namespace Journal.Forests.Representation

variable {E V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def prepend {d : Nat} (a : ℚ) (r : Fin d → ℚ) : Fin (d + 1) → ℚ := Fin.cons a r

theorem columnRank_map (v : E → V) (s : Finset E) (f : V →ₗ[ℚ] W)
    (hf : Function.Injective f) : columnRank (fun e => f (v e)) s = columnRank v s := by
  rw [columnRank, columnRank]
  have hset : Set.range (fun e : s => f (v e)) = f '' Set.range (fun e : s => v e) := by
    rw [← Set.range_comp]
    rfl
  rw [hset, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm

/-- Regroup the old vector, the earlier appended rows and the new row. -/
private def regroup (V : Type*) [AddCommGroup V] [Module ℚ V] (d : Nat) :
    ((V × (Fin d → ℚ)) × ℚ) ≃ₗ[ℚ] (V × (Fin (d + 1) → ℚ)) where
  toFun p := (p.1.1, prepend p.2 p.1.2)
  invFun p := ((p.1, fun j => p.2 j.succ), p.2 0)
  left_inv p := by rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext i
    cases i using Fin.cases <;> rfl
  map_add' p q := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    cases i using Fin.cases <;> rfl
  map_smul' a p := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    cases i using Fin.cases <;> rfl

set_option maxHeartbeats 120000 in
theorem columnRank_regroup {d : Nat} (v : E → V) (earlier : E → Fin d → ℚ)
    (row : E → ℚ) (s : Finset E) :
    columnRank (fun e => (v e, prepend (row e) (earlier e))) s =
      columnRank (fun e => ((v e, earlier e), row e)) s := by
  let L := regroup V d
  change columnRank (fun e => L.toLinearMap ((v e, earlier e), row e)) s = _
  apply columnRank_map
  exact L.injective

end Journal.Forests.Representation
