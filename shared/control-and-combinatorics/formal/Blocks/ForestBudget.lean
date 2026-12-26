import Blocks.Components
import Forests.Incidence
import Mathlib.Algebra.BigOperators.Fin

namespace Journal.Blocks

open Journal.Forests

/-- If each selected edge has endpoints with the same representative, the
selected forest has at most one edge per non-representative vertex. -/
theorem forest_card_le_nonrepresentatives {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] (G : LabelledGraph V E) (s : E → Prop)
    [DecidablePred s] (hf : G.Forest s) (rep : V → V)
    (hedges : ∀ e, s e → rep (G.ends e).1 = rep (G.ends e).2) :
    Fintype.card {e // s e} ≤ Fintype.card {v // rep v ≠ v} := by
  classical
  let retained := Finset.univ.filter fun v => rep v ≠ v
  let ref := retained.toList.map fun v => (rep v, v)
  have href (v : V) : Reach (fun u w => (u, w) ∈ ref ∨ (w, u) ∈ ref) (rep v) v := by
    by_cases hv : rep v = v
    · rw [hv]
      exact .refl
    · exact Reach.edge (Or.inl (List.mem_map.mpr ⟨v, by simp [retained, hv], rfl⟩))
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have hlen : ref.length = retained.card := by simp [ref]
  rw [show (Finset.univ.filter fun v => rep v ≠ v) = retained from rfl, ← hlen]
  apply forest_card_le_of_reference _ (LabelledGraph.forest_mono hf (by simp))
  intro e he
  have hs := (Finset.mem_filter.mp he).2
  have hu := (href (G.ends e).1).reverse (fun h => h.symm)
  have hv := href (G.ends e).2
  rw [hedges e hs] at hu
  exact hu.trans hv

#print axioms Journal.Blocks.forest_card_le_nonrepresentatives

end Journal.Blocks
