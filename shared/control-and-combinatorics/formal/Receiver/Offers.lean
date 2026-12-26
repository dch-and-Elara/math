import Receiver.ComplexWitness
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace Journal.Receiver

open Matrix Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

attribute [local irreducible] projector

abbrev Outcome := Option Label

def OrthogonalOffers (s : Finset Label) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → projector i * projector j = 0

noncomputable def offeredSum (s : Finset Label) : Q := ∑ i ∈ s, projector i

noncomputable def bobEffect (s : Finset Label) : Outcome → Q
  | none => 1 - offeredSum s
  | some i => if i ∈ s then projector i else 0

@[simp] theorem bobEffect_none (s : Finset Label) : bobEffect s none = 1 - offeredSum s := rfl

theorem bobEffect_some (s : Finset Label) (i : Label) :
    bobEffect s (some i) = if i ∈ s then projector i else 0 := rfl

theorem projector_mul_offeredSum {s : Finset Label} (h : OrthogonalOffers s)
    {i : Label} (hi : i ∈ s) : projector i * offeredSum s = projector i := by
  rw [offeredSum, Finset.mul_sum, Finset.sum_eq_single i]
  · exact projector_square i
  · exact fun j hj hji => h i hi j hj hji.symm
  · exact fun hn => (hn hi).elim

theorem offeredSum_square {s : Finset Label} (h : OrthogonalOffers s) :
    offeredSum s * offeredSum s = offeredSum s := by
  conv_lhs => rw [offeredSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  exact fun i hi => projector_mul_offeredSum h hi

theorem offeredSum_adjoint (s : Finset Label) : (offeredSum s)ᴴ = offeredSum s := by
  simp [offeredSum, Matrix.conjTranspose_sum, projector_adjoint]

theorem bobEffect_positive {s : Finset Label} (h : OrthogonalOffers s) (o : Outcome) :
    (bobEffect s o).PosSemidef := by
  cases o with
  | none =>
    have hadj : (1 - offeredSum s)ᴴ = 1 - offeredSum s := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, offeredSum_adjoint]
    have hsq : (1 - offeredSum s) * (1 - offeredSum s) = 1 - offeredSum s := by
      simp [sub_mul, mul_sub, offeredSum_square h]
    have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - offeredSum s)
    rwa [hadj, hsq] at hp
  | some i =>
    rw [bobEffect_some]
    split_ifs
    · exact projector_positive i
    · exact Matrix.PosSemidef.zero

theorem bobEffect_total (s : Finset Label) : (∑ o : Outcome, bobEffect s o) = 1 := by
  rw [Fintype.sum_option, bobEffect_none]
  simp_rw [bobEffect_some]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (· ∈ s) = s := by ext i; simp
  rw [hs]
  exact sub_add_cancel _ _

theorem active_mul_bobEffect_same {s : Finset Label} {i : Label} (hi : i ∈ s) :
    activeState i * bobEffect s (some i) = activeState i := by
  rw [bobEffect_some, ite_eq_left hi, state_mul_projector]

theorem active_mul_bobEffect_other {s : Finset Label} (h : OrthogonalOffers s)
    {i : Label} (hi : i ∈ s) {o : Outcome} (hio : o ≠ some i) :
    activeState i * bobEffect s o = 0 := by
  cases o with
  | none =>
    rw [bobEffect_none, Matrix.mul_sub, mul_one]
    have he : activeState i * offeredSum s = activeState i := by
      calc
        _ = activeState i * projector i * offeredSum s := by rw [state_mul_projector]
        _ = activeState i := by rw [Matrix.mul_assoc, projector_mul_offeredSum h hi, state_mul_projector]
    rw [he, sub_self]
  | some j =>
    rw [bobEffect_some]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, ← state_mul_projector i, Matrix.mul_assoc,
        h i hi j hj (fun he => hio (congrArg some he.symm)), mul_zero]
    · rw [ite_eq_right hj, mul_zero]

theorem offered_marginal {s : Finset Label} {i : Label} (hi : i ∈ s) :
    (rho * bobEffect s (some i)).trace.re = Cell.receiverWeight := by
  rw [bobEffect_some, ite_eq_left hi, rho_projector_trace]

theorem bob_unoffered {s : Finset Label} {i : Label} (hi : i ∉ s) : bobEffect s (some i) = 0 := by
  rw [bobEffect_some, ite_eq_right hi]

theorem complement_marginal (s : Finset Label) :
    (rho * bobEffect s none).trace.re = 1 - (s.card : ℝ) * Cell.receiverWeight := by
  rw [bobEffect_none, Matrix.mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, rho_trace]
  simp only [Complex.one_re, sub_right_inj]
  rw [offeredSum, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp

/-- A measurable list of offers can be given directly via its compatible finite set. -/
structure OfferSchedule (X : Type*) [MeasurableSpace X] where
  labels : X → Finset Label
  measurable_labels : Measurable labels
  orthogonal : ∀ y, OrthogonalOffers (labels y)

private def fits (s : Finset Label) (i : Label) : Prop :=
  ∀ j ∈ s, i ≠ j → projector i * projector j = 0

private noncomputable def accept (s : Finset Label) (i : Label) : Finset Label :=
  @ite (Finset Label) (fits s i) (Classical.propDecidable _) (insert i s) s

private theorem accept_orthogonal {s : Finset Label} (h : OrthogonalOffers s) (i : Label) :
    OrthogonalOffers (accept s i) := by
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
        exact projector_swap_zero (hc j hj hjl.symm)
      · exact h j hj l hl hjl
  · exact h

private theorem foldl_orthogonal (cs : List Label) {s : Finset Label} (h : OrthogonalOffers s) :
    OrthogonalOffers (cs.foldl accept s) := by
  induction cs generalizing s with
  | nil => exact h
  | cons i cs ih => rw [List.foldl_cons]; exact ih (accept_orthogonal h i)

/-- Process any ordered list, keeping a candidate exactly when it is orthogonal
to the already offered distinct labels. Each label appears once in the POVM. -/
noncomputable def greedy (cs : List Label) : Finset Label := cs.foldl accept ∅

theorem greedy_orthogonal (cs : List Label) : OrthogonalOffers (greedy cs) :=
  foldl_orthogonal cs (by simp [OrthogonalOffers])

set_option linter.constructorNameAsVariable false in
theorem greedy_mem_candidates {cs : List Label} {i : Label} (hi : i ∈ greedy cs) : i ∈ cs := by
  classical
  have h (ds : List Label) (s : Finset Label) (hi : i ∈ ds.foldl accept s) : i ∈ s ∨ i ∈ ds := by
    induction ds generalizing s with
    | nil => exact Or.inl hi
    | cons j ds ih =>
      rw [List.foldl_cons] at hi
      rcases ih (accept s j) hi with hj | hj
      · unfold accept at hj
        split_ifs at hj
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inr (by simp)
          · exact Or.inl hj
        · exact Or.inl hj
      · exact Or.inr (List.mem_cons_of_mem j hj)
  simpa [greedy] using h cs ∅ hi

private theorem foldl_keeps {α : Type*} (step : Finset α → α → Finset α)
    (retain : ∀ s j i, i ∈ s → i ∈ step s j) (l : List α) (s : Finset α) (i : α) :
    i ∈ s → i ∈ l.foldl step s := by
  induction l generalizing s with
  | nil => exact id
  | cons j l ih =>
    intro hi
    rw [List.foldl_cons]
    exact ih (step s j) (retain s j i hi)

private theorem mem_ite_insert {α : Type*} [DecidableEq α] (p : Prop) [Decidable p]
    (s : Finset α) (j i : α) (hi : i ∈ s) : i ∈ (if p then insert j s else s) := by
  split_ifs
  · exact Finset.mem_insert_of_mem hi
  · exact hi

private theorem accept_keeps (s : Finset Label) (j i : Label) (hi : i ∈ s) : i ∈ accept s j := by
  exact @mem_ite_insert Label inferInstance (fits s j) (Classical.propDecidable _) s j i hi

private theorem accept_rejected (s : Finset Label) (i : Label) (hi : i ∉ accept s i) :
    ∃ j ∈ s, i ≠ j ∧ projector i * projector j ≠ 0 := by
  classical
  unfold accept at hi
  split_ifs at hi with hc
  · exact (hi (Finset.mem_insert_self _ _)).elim
  · change ¬ ∀ j ∈ s, i ≠ j → projector i * projector j = 0 at hc
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hc
    have hm : j ∈ s := by
      by_contra h
      exact hj (fun h' => (h h').elim)
    have hne : i ≠ j := by
      intro he
      exact hj (fun _ h' => (h' he).elim)
    exact ⟨j, hm, hne, fun hz => hj (fun _ _ => hz)⟩

attribute [local irreducible] accept greedy

set_option linter.constructorNameAsVariable false in
theorem greedy_rejected {pre post : List Label} {i : Label}
    (hi : i ∉ greedy (pre ++ i :: post)) :
    ∃ j ∈ greedy pre, i ≠ j ∧ projector i * projector j ≠ 0 := by
  have hsplit : greedy (pre ++ i :: post) = post.foldl accept (accept (greedy pre) i) := by
    simp only [greedy, List.foldl_append, List.foldl_cons]
  have hkeep : i ∈ accept (greedy pre) i → i ∈ post.foldl accept (accept (greedy pre) i) :=
    @foldl_keeps Label accept accept_keeps post (accept (greedy pre) i) i
  have hmiss : i ∉ post.foldl accept (accept (greedy pre) i) := by rwa [← hsplit]
  exact accept_rejected (greedy pre) i (fun h => hmiss (hkeep h))

private theorem measurable_list_postcompose {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ls : X → List Label) (hm : ∀ l, MeasurableSet {y | ls y = l}) (f : List Label → Y) :
    Measurable (f ∘ ls) := by
  intro A hA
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

/-- Pass an already orthogonal measurable list directly to the Born construction. -/
noncomputable def OfferSchedule.ofList {X : Type*} [MeasurableSpace X]
    (ls : X → List Label) (hm : ∀ l, MeasurableSet {y | ls y = l})
    (ho : ∀ y, OrthogonalOffers (ls y).toFinset) : OfferSchedule X where
  labels := fun y => (ls y).toFinset
  measurable_labels := measurable_list_postcompose ls hm List.toFinset
  orthogonal := ho

/-- Every measurable candidate list has an admissible greedy offer schedule. -/
noncomputable def OfferSchedule.ofCandidates {X : Type*} [MeasurableSpace X]
    (ls : X → List Label) (hm : ∀ l, MeasurableSet {y | ls y = l}) : OfferSchedule X where
  labels := fun y => greedy (ls y)
  measurable_labels := measurable_list_postcompose ls hm greedy
  orthogonal := fun y => greedy_orthogonal (ls y)

#print axioms bobEffect_positive
#print axioms active_mul_bobEffect_other
#print axioms OfferSchedule.ofCandidates
#print axioms greedy_rejected

end Journal.Receiver
