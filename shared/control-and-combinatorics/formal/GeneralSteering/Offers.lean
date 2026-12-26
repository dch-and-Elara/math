import Gaussian.FiniteQuantumModel

namespace Journal.GeneralSteering

open Journal.Gaussian Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

/-- Inputs to the finite steering construction. The support equation uses
the range inclusion of each active state in the range of its projector. -/
structure SteeringData (n N : ℕ) where
  rho : QuantumMatrix n
  rho_positive : rho.PosSemidef
  rho_trace : rho.trace = 1
  substate : Fin N → QuantumMatrix n
  substate_positive : ∀ i, (substate i).PosSemidef
  substate_le : ∀ i, (rho - substate i).PosSemidef
  projector : Fin N → QuantumMatrix n
  projector_adjoint : ∀ i, (projector i)ᴴ = projector i
  projector_square : ∀ i, projector i * projector i = projector i
  substate_supported : ∀ i, substate i * projector i = substate i

abbrev Outcome (N : ℕ) := Option (Fin N)

instance (N : ℕ) : MeasurableSpace (Outcome N) := ⊤
instance (N : ℕ) : MeasurableSingletonClass (Outcome N) := ⟨fun _ => trivial⟩

variable {n N : ℕ} (D : SteeringData n N)

def OrthogonalOffers (s : Finset (Fin N)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D.projector i * D.projector j = 0

theorem projector_swap_zero {i j : Fin N} (h : D.projector i * D.projector j = 0) :
    D.projector j * D.projector i = 0 := by
  have hc := congrArg Matrix.conjTranspose h
  rwa [Matrix.conjTranspose_mul, D.projector_adjoint, D.projector_adjoint,
    Matrix.conjTranspose_zero] at hc

private def fits (s : Finset (Fin N)) (i : Fin N) : Prop :=
  ∀ j ∈ s, i ≠ j → D.projector i * D.projector j = 0

private noncomputable def accept (s : Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  @ite _ (fits D s i) (Classical.propDecidable _) (insert i s) s

private theorem accept_orthogonal {s : Finset (Fin N)} (h : OrthogonalOffers D s) (i : Fin N) :
    OrthogonalOffers D (accept D s i) := by
  classical
  unfold accept
  split_ifs with hc
  · intro j hj l hl hjl
    rcases Finset.mem_insert.mp hj with he | hj
    · subst j
      rcases Finset.mem_insert.mp hl with he | hl
      · exact (hjl he.symm).elim
      · exact hc l hl hjl
    · rcases Finset.mem_insert.mp hl with he | hl
      · subst l
        exact projector_swap_zero D (hc j hj hjl.symm)
      · exact h j hj l hl hjl
  · exact h

private theorem foldl_orthogonal (cs : List (Fin N)) {s : Finset (Fin N)}
    (h : OrthogonalOffers D s) : OrthogonalOffers D (cs.foldl (accept D) s) := by
  induction cs generalizing s with
  | nil => exact h
  | cons i cs ih => exact ih (accept_orthogonal D h i)

/-- Keep each candidate if its projector is orthogonal to all the already
offered distinct labels. Repeated labels are recorded just once. -/
noncomputable def greedy (cs : List (Fin N)) : Finset (Fin N) := cs.foldl (accept D) ∅

theorem greedy_orthogonal (cs : List (Fin N)) : OrthogonalOffers D (greedy D cs) :=
  foldl_orthogonal D cs (by simp [OrthogonalOffers])

theorem greedy_mem_candidates {cs : List (Fin N)} {i : Fin N} (hi : i ∈ greedy D cs) :
    i ∈ cs := by
  classical
  have h (ds : List (Fin N)) (s : Finset (Fin N)) (hs : i ∈ ds.foldl (accept D) s) :
      i ∈ s ∨ i ∈ ds := by
    induction ds generalizing s with
    | nil => exact Or.inl hs
    | cons j ds ih =>
      rw [List.foldl_cons] at hs
      rcases ih (accept D s j) hs with hj | hj
      · unfold accept at hj
        split_ifs at hj
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inr (by simp)
          · exact Or.inl hj
        · exact Or.inl hj
      · exact Or.inr (List.mem_cons_of_mem j hj)
  simpa [greedy] using h cs ∅ hi

private theorem accept_keeps (s : Finset (Fin N)) (i : Fin N) : s ⊆ accept D s i := by
  intro j hj
  unfold accept
  split_ifs
  · exact Finset.mem_insert_of_mem hj
  · exact hj

private theorem foldl_keeps (cs : List (Fin N)) (s : Finset (Fin N)) :
    s ⊆ cs.foldl (accept D) s := by
  induction cs generalizing s with
  | nil => exact fun _ h => h
  | cons i cs ih => exact (accept_keeps D s i).trans (ih (accept D s i))

theorem greedy_prefix_subset (pre post : List (Fin N)) :
    greedy D pre ⊆ greedy D (pre ++ post) := by
  simpa only [greedy, List.foldl_append] using foldl_keeps D post (greedy D pre)

private theorem accept_rejected (s : Finset (Fin N)) (i : Fin N) (hi : i ∉ accept D s i) :
    ∃ j ∈ s, i ≠ j ∧ D.projector i * D.projector j ≠ 0 := by
  classical
  unfold accept at hi
  split_ifs at hi with hc
  · exact (hi (Finset.mem_insert_self _ _)).elim
  · change ¬ ∀ j ∈ s, i ≠ j → D.projector i * D.projector j = 0 at hc
    push Not at hc
    exact hc

/-- A rejected candidate has an incompatible label already accepted in
its prefix, which persists in the final offer set. -/
theorem greedy_rejected {pre post : List (Fin N)} {i : Fin N}
    (hi : i ∉ greedy D (pre ++ i :: post)) :
    ∃ j ∈ greedy D pre, i ≠ j ∧ D.projector i * D.projector j ≠ 0 := by
  apply accept_rejected D (greedy D pre) i
  intro h
  apply hi
  simpa only [greedy, List.foldl_append, List.foldl_cons] using
    foldl_keeps D post (accept D (greedy D pre) i) h

/-- The schedule records the measurable, mutually compatible set offered
at each receiver input. -/
structure OfferSchedule (D : SteeringData n N) (X : Type*) [MeasurableSpace X] where
  labels : X → Finset (Fin N)
  measurable_labels : Measurable labels
  orthogonal : ∀ y, OrthogonalOffers D (labels y)

private theorem measurable_list_postcompose {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ls : X → List (Fin N)) (hm : ∀ l, MeasurableSet {y | ls y = l}) (f : List (Fin N) → Y) :
    Measurable (f ∘ ls) := by
  intro A _
  rw [show (f ∘ ls) ⁻¹' A = ⋃ l : {l // f l ∈ A}, {y | ls y = l.val} by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨⟨ls y, hy⟩, rfl⟩
    · intro hy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hy
      change ls y = l.val at hl
      change f (ls y) ∈ A
      rw [hl]
      exact l.property]
  exact MeasurableSet.iUnion (fun l => hm l.val)

noncomputable def OfferSchedule.ofCandidates {X : Type*} [MeasurableSpace X]
    (ls : X → List (Fin N)) (hm : ∀ l, MeasurableSet {y | ls y = l}) : OfferSchedule D X where
  labels y := greedy D (ls y)
  measurable_labels := measurable_list_postcompose ls hm (greedy D)
  orthogonal y := greedy_orthogonal D (ls y)

theorem OfferSchedule.rejected {X : Type*} [MeasurableSpace X]
    (ls : X → List (Fin N)) (hm : ∀ l, MeasurableSet {y | ls y = l})
    {y : X} {i : Fin N} (hi : i ∉ (OfferSchedule.ofCandidates D ls hm).labels y) :
    i ∉ ls y ∨ ∃ pre post j, ls y = pre ++ i :: post ∧ j ∈ greedy D pre ∧
      j ∈ (OfferSchedule.ofCandidates D ls hm).labels y ∧
      i ≠ j ∧ D.projector i * D.projector j ≠ 0 := by
  by_cases hc : i ∈ ls y
  · obtain ⟨pre, post, hls⟩ := List.append_of_mem hc
    have hmiss : i ∉ greedy D (pre ++ i :: post) := by
      change i ∉ greedy D (ls y) at hi
      rwa [← hls]
    obtain ⟨j, hj, hne, horth⟩ := greedy_rejected D hmiss
    right
    refine ⟨pre, post, j, hls, hj, ?_, hne, horth⟩
    change j ∈ greedy D (ls y)
    rw [hls]
    exact greedy_prefix_subset D pre (i :: post) hj
  · exact Or.inl hc

#print axioms greedy_orthogonal
#print axioms greedy_rejected
#print axioms OfferSchedule.ofCandidates
#print axioms OfferSchedule.rejected

end Journal.GeneralSteering
