import Tower.DetectArchive

namespace Seven.Tower.Detection
open Seven.Descent Seven.Descent.Global Seven.Tower.LocalGlobal
noncomputable section
variable {r : Run} {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ v, AddCommGroup (L v)] {loc : ∀ v, G →+ L v} {δ : H →+ G}

/-- Use exactly the same comparison of all local conditions as the global count. -/
theorem lift_column (hr : r ∈ Archive.allRuns) (D : DescentMaps loc δ r)
    {t : K r.side} (ht : Column r t) :
    ∃ x : selmer loc δ, toClass D x.val = cl t := by
  obtain ⟨b,hb,he⟩ := ht
  let x := (toClass D).symm (globalBasis hr b).val
  have hx : toClass D x = (globalBasis hr b).val := Equiv.apply_symm_apply _ _
  refine ⟨⟨x,?_⟩,hx.trans ((basis_pick hr b).trans he)⟩
  rw [all_local hr D,hx]
  exact ⟨(globalBasis hr b).property,(matrix_test hr D b).mp hb⟩

end
#print axioms lift_column
end Seven.Tower.Detection
