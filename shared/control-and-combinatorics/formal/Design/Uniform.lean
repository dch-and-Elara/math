import Design.Schedule
import Ordinary.Assignment
import Tree.SpecialForest

namespace Journal.Forests
open scoped Classical

/-- A balanced list of common forests for the actual split graphs, without a
matroid intersection or polytope theorem as input. -/
theorem uniform_split {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    ∃ s : (Fin t × Fin 3 × Fin (2 * k)) → SplitLabel k t → Prop,
      (∀ x, (splitG k t).CommonForest (splitH k t) (s x)) ∧
      ∀ e, ∑ x, (if s x e then 1 else 0 : ℕ) = 2 * (3 * t + k - 1) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := demand_bounds hk ht
  have hex (b : Fin t) :=
    ordinary_assignment (T := Slots k b) hk (demand t)
      (fun i => (demand_sum hk ht i).trans (slots_card k b).symm)
      ha hb hc (by rw [slots_card]; exact hd) he
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hex
  refine ⟨schedule f, ?_, schedule_total hk ht f (fun b => (hf b).2)⟩
  rintro ⟨b,i,u⟩
  apply special_forest hk b i
  · intro e
    simp only [schedule, dite_eq_left, iff_self]
  · intro c h
    have heq : (fun e => schedule f (b,i,u) (c,e)) = f c (⟨b,Ne.symm h⟩,i,u) := by
      funext e
      simp only [schedule, dite_eq_right (Ne.symm h)]
    rw [heq]
    exact (hf c).1 _

#print axioms uniform_split
end Journal.Forests

