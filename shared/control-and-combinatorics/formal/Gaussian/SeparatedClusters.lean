
import Std

namespace Journal.Gaussian

/--
Choose representatives for a finite family of cells. Cells in the same cluster
are close, and distinct representatives are far apart. In the distance-gap
application of r2 §3.1, two close steps have length below the far threshold.
-/
theorem separatedClusterRepresentatives {ι : Type} (near far : ι → ι → Prop)
    (refl_near : ∀ i, near i i)
    (symm_near : ∀ {i j}, near i j → near j i)
    (gap : ∀ i j, near i j ∨ far i j)
    (no_short_bridge : ∀ {i j k}, near i j → near j k → ¬ far i k)
    (cells : List ι) :
    ∃ reps : List ι,
      (∀ i ∈ reps, i ∈ cells) ∧
      reps.Pairwise far ∧
      (∀ i ∈ cells, ∃ j ∈ reps, near i j) ∧
      (∀ i j : ι, (∃ k ∈ reps, near i k ∧ near j k) → near i j) := by
  classical
  have trans_near : ∀ {i j k}, near i j → near j k → near i k := by
    intro i j k hij hjk
    exact (gap i k).resolve_right (no_short_bridge hij hjk)
  induction cells with
  | nil =>
      exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons i cells ih =>
      obtain ⟨reps, subset, separate, cover, same⟩ := ih
      by_cases hi : ∃ j ∈ reps, near i j
      · refine ⟨reps, ?_, separate, ?_, same⟩
        · intro j hj
          exact List.mem_cons_of_mem i (subset j hj)
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi
          · exact cover j hj
      · refine ⟨i :: reps, ?_, List.pairwise_cons.mpr ⟨?_, separate⟩, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem i (subset j hj)
        · intro j hj
          exact (gap i j).resolve_left (fun h => hi ⟨j, hj, h⟩)
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨_, List.mem_cons_self, refl_near _⟩
          · obtain ⟨k, hk, hjk⟩ := cover j hj
            exact ⟨k, List.mem_cons_of_mem i hk, hjk⟩
        · rintro j k ⟨l, _, hjl, hkl⟩
          exact trans_near hjl (symm_near hkl)

#print axioms separatedClusterRepresentatives

end Journal.Gaussian
