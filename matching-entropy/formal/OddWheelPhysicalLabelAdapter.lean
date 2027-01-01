import OddWheelActualPerfectSets

/-! Typed label adapter for contracted wheel graphs. The target edge class is
an actual endpoint-preserving projection supplied by the original contraction
geometry. A physically occupied class cannot carry two selected labels. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {A : Type*}

def projectedDegree (π : A→Edge r) (S : Finset A) (v : Node r) : ℝ := by
  classical
  exact ∑ a ∈ S, if incident (π a) v then 1 else 0

def projectedPerfect (π : A→Edge r) (S : Finset A) : Prop := ∀ v,projectedDegree π S v=1

theorem occupied_fibre_card (π : A→Edge r) (S : Finset A)
    (h : projectedPerfect π S) (e : Edge r) : (S.filter fun a=>π a=e).card≤1 := by
  classical
  have hh : (((S.filter fun a=>π a=e).card:ℕ):ℝ)≤1 := by
    calc
      _ = ∑ a ∈ (S.filter fun a=>π a=e),(if incident (π a) (source e) then (1:ℝ) else 0) := by
        have hg (a : A) (ha : a∈S.filter (fun a=>π a=e)) : incident (π a) (source e) := by
          rw [(Finset.mem_filter.mp ha).2]
          exact Or.inl rfl
        calc
          _ = ∑ _a ∈ (S.filter fun a=>π a=e),(1:ℝ) := by simp
          _ = _ := Finset.sum_congr rfl (fun a ha=>(if_pos (hg a ha)).symm)
      _ ≤ projectedDegree π S (source e) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro a _ _
        split <;> norm_num
      _ = 1 := h _
  exact_mod_cast hh

theorem occupied_labels_project_injectively (π : A→Edge r) (S : Finset A)
    (h : projectedPerfect π S) : Set.InjOn π (S : Set A) := by
  intro a ha b hb hab
  have hC := Finset.card_le_one.mp (occupied_fibre_card π S h (π b))
  exact hC a (Finset.mem_filter.mpr ⟨ha,hab⟩) b (Finset.mem_filter.mpr ⟨hb,rfl⟩)

theorem degree_image_if_injective (π : A→Edge r) (S : Finset A) (h : Set.InjOn π (S : Set A))
    (v : Node r) : degree (S.image π) v=projectedDegree π S v := by
  classical
  unfold degree projectedDegree
  exact Finset.sum_image (fun _ ha _ hb he=>h ha hb he)

theorem labelled_set_projects_to_actual_matching (hr : 1≤r) (π : A→Edge r) (S : Finset A)
    (h : projectedPerfect π S) :
    ∃! m : Matching r,actualChosenEdges m=S.image π := by
  apply exact_perfect_set_matching hr
  intro v
  rw [degree_image_if_injective π S (occupied_labels_project_injectively π S h) v]
  exact h v

abbrev FibreLabels (π : A→Edge r) (e : Edge r) := {a : A // π a=e}

def flattenedChoice {π : A→Edge r} (z : Choices (FibreLabels π)) (e : Edge r) : Option A :=
  (z e).map Subtype.val

variable [Fintype A] [DecidableEq A]

def readActualLabels (π : A→Edge r) (z : Choices (FibreLabels π)) : Finset A :=
  Finset.univ.filter (fun a=>flattenedChoice z (π a)=some a)

theorem labelled_readout_injective (π : A→Edge r) (z : Choices (FibreLabels π)) :
    Set.InjOn π (readActualLabels π z : Set A) := by
  intro a ha b hb h
  have hA := (Finset.mem_filter.mp ha).2
  have hB := (Finset.mem_filter.mp hb).2
  rw [h,hB] at hA
  exact (Option.some.inj hA).symm

theorem labelled_actual_image (π : A→Edge r) (m : Matching r)
    (z : Choices (FibreLabels π)) (hz : realizes m z) :
    (readActualLabels π z).image π=actualChosenEdges m := by
  classical
  ext e
  simp only [Finset.mem_image,actualChosenEdges,Finset.mem_filter,Finset.mem_univ,true_and,
    readActualLabels]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h := hz (π a)
    cases hj : z (π a) <;> simp_all [flattenedChoice]
  · intro he
    have h := hz e
    rw [he] at h
    cases hj : z e with
    | none => simp [hj] at h
    | some a =>
      refine ⟨a.val,?_,a.property⟩
      rw [a.property]
      simp [flattenedChoice,hj]

theorem labelled_actual_readout_perfect (hr : 1≤r) (π : A→Edge r) (m : Matching r)
    (z : Choices (FibreLabels π)) (hz : realizes m z) :
    projectedPerfect π (readActualLabels π z) := by
  intro v
  rw [← degree_image_if_injective π _ (labelled_readout_injective π z),
    labelled_actual_image π m z hz]
  exact actual_chosen_perfect hr m v

#print axioms occupied_fibre_card
#print axioms labelled_set_projects_to_actual_matching
#print axioms labelled_actual_image
#print axioms labelled_actual_readout_perfect
end
end MFS.OddWheelLabelled
