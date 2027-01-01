import OddWheelPhysicalLabelAdapter

/-! Inverse for the typed label-class adapter. A genuine physical
incidence-one set and a simple matching with one label per selected edge
represent the same finite matching. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open Finset
noncomputable section
variable {r : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

def choiceFromPhysical (π : A→Edge r) (S : Finset A) (e : Edge r) : Option (FibreLabels π e) :=
  if h : ∃ a∈S,π a=e then some ⟨Classical.choose h,(Classical.choose_spec h).2⟩ else none

theorem read_choice_from_physical (π : A→Edge r) (S : Finset A) (hS : projectedPerfect π S) :
    readActualLabels π (choiceFromPhysical π S)=S := by
  classical
  ext a
  simp only [readActualLabels,Finset.mem_filter,Finset.mem_univ,true_and,flattenedChoice]
  by_cases h : ∃ b∈S,π b=π a
  · rw [choiceFromPhysical,dif_pos h]
    change some (Classical.choose h)=some a ↔ a∈S
    rw [Option.some.injEq]
    constructor
    · intro he
      exact he ▸ (Classical.choose_spec h).1
    · intro ha
      obtain ⟨hb,hb'⟩ := Classical.choose_spec h
      exact occupied_labels_project_injectively π S hS hb ha hb'
  · rw [choiceFromPhysical,dif_neg h]
    constructor
    · intro he
      cases he
    · intro ha
      exact False.elim (h ⟨a,ha,rfl⟩)

omit [Fintype A] [DecidableEq A] in
theorem choice_from_physical_realizes (π : A→Edge r) (S : Finset A) (m : Matching r)
    (hm : actualChosenEdges m=S.image π) : realizes m (choiceFromPhysical π S) := by
  classical
  intro e
  have he : (∃ a∈S,π a=e) ↔ used m e=true := by
    rw [← Finset.mem_image,← hm]
    simp [actualChosenEdges]
  by_cases h : ∃ a∈S,π a=e
  · rw [choiceFromPhysical,dif_pos h,he.mp h]
    rfl
  · have hn : used m e=false := Bool.eq_false_iff.mpr (fun hh=>h (he.mpr hh))
    rw [choiceFromPhysical,dif_neg h,hn]
    rfl

omit [Fintype A] [DecidableEq A] in
theorem flattened_choice_projects {π : A→Edge r} (z : Choices (FibreLabels π))
    (e : Edge r) (a : A) (ha : flattenedChoice z e=some a) : π a=e := by
  cases hz : z e with
  | none => simp [flattenedChoice,hz] at ha
  | some b =>
    have he : b.val=a := by simpa [flattenedChoice,hz] using ha
    exact he ▸ b.property

theorem same_readout_same_assignment (π : A→Edge r)
    (z z' : Choices (FibreLabels π)) (h : readActualLabels π z=readActualLabels π z') : z=z' := by
  funext e
  have hz_z' (a : A) (ha : flattenedChoice z e=some a) : flattenedChoice z' e=some a := by
    have he := flattened_choice_projects z e a ha
    have hr : a∈readActualLabels π z := by simp [readActualLabels,he,ha]
    rw [h] at hr
    simpa [readActualLabels,he] using hr
  have hz'_z (a : A) (ha : flattenedChoice z' e=some a) : flattenedChoice z e=some a := by
    have he := flattened_choice_projects z' e a ha
    have hr : a∈readActualLabels π z' := by simp [readActualLabels,he,ha]
    rw [← h] at hr
    simpa [readActualLabels,he] using hr
  have hf : flattenedChoice z e=flattenedChoice z' e := by
    cases ha : flattenedChoice z e with
    | some a => exact (hz_z' a ha).symm
    | none =>
      cases hb : flattenedChoice z' e with
      | none => rfl
      | some a =>
        have hnone : (none : Option A)=some a := ha.symm.trans (hz'_z a hb)
        cases hnone
  cases ha : z e <;> cases hb : z' e <;> simp [flattenedChoice,ha,hb] at hf ⊢
  exact Subtype.ext hf

structure ActualLabelChoice (π : A→Edge r) where
  m : Matching r
  z : Choices (FibreLabels π)
  valid : realizes m z

omit [Fintype A] [DecidableEq A] in
theorem ActualLabelChoice.eq_fields {π : A→Edge r} {x y : ActualLabelChoice π}
    (hm : x.m=y.m) (hz : x.z=y.z) : x=y := by cases x; cases y; cases hm; cases hz; rfl

def actual_physical_label_choice_equiv (hr : 1≤r) (π : A→Edge r) :
    ActualLabelChoice π ≃ {S : Finset A // projectedPerfect π S} :=
  Equiv.ofBijective
    (fun x=>⟨readActualLabels π x.z,labelled_actual_readout_perfect hr π x.m x.z x.valid⟩)
    ⟨by
      intro x y h
      have he : readActualLabels π x.z=readActualLabels π y.z := congrArg Subtype.val h
      have hm₁ := labelled_actual_image π x.m x.z x.valid
      have hm₂ := labelled_actual_image π y.m y.z y.valid
      have hm : actualChosenEdges x.m=actualChosenEdges y.m := hm₁.symm.trans
        ((congrArg (fun S : Finset A=>S.image π) he).trans hm₂)
      have hM : x.m=y.m := (matchingPerfectEquiv hr).injective (Subtype.ext hm)
      exact ActualLabelChoice.eq_fields hM (same_readout_same_assignment π x.z y.z he),
    by
      intro ⟨S,hS⟩
      obtain ⟨m,hm,_⟩ := labelled_set_projects_to_actual_matching hr π S hS
      refine ⟨⟨m,choiceFromPhysical π S,choice_from_physical_realizes π S m hm⟩,?_⟩
      exact Subtype.ext (read_choice_from_physical π S hS)⟩

#print axioms read_choice_from_physical
#print axioms same_readout_same_assignment
#print axioms actual_physical_label_choice_equiv
end
end MFS.OddWheelLabelled
