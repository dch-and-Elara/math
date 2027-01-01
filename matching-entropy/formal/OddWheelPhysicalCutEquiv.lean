import OddWheelActualPerfectSets
import Mathlib.Tactic.Tauto

/-! Exact L34 physical matching restriction/gluing. The cut label is the
literal original edge, not only its endpoint. A contracted child has the
original degree at each retained vertex and one edge incident to the single
contracted opposite root. Parallel crossing labels therefore stay distinct. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section

def other {r : ℕ} (U : Finset (Node r)) : Finset (Node r) := Finset.univ \ U

theorem other_mem {r : ℕ} {U : Finset (Node r)} {v : Node r} :
    v∈other U↔v∉U := by simp [other]

def touches {r : ℕ} (U : Finset (Node r)) (e : Edge r) : Prop :=
  source e∈U ∨ target e∈U

theorem touch_incident {r : ℕ} {U : Finset (Node r)} {e : Edge r} {v : Node r}
    (hv : v∈U) (hi : incident e v) : touches U e := by
  rcases hi with h|h
  · exact Or.inl (by rw [h]; exact hv)
  · exact Or.inr (by rw [h]; exact hv)

theorem double_touch_iff_crossing {r : ℕ} (U : Finset (Node r)) (e : Edge r) :
    touches U e ∧ touches (other U) e ↔ crossing U e := by
  simp only [touches,crossing,other_mem]
  tauto

theorem opposite_same_crossing {r : ℕ} (U : Finset (Node r)) (e : Edge r) :
    crossing (other U) e↔crossing U e := by
  simp only [crossing,other_mem,not_not]
  exact or_comm

def restrictTouches {r : ℕ} (S : Finset (Edge r)) (U : Finset (Node r)) : Finset (Edge r) := by
  classical
  exact S.filter (touches U)

def restrictCrosses {r : ℕ} (S : Finset (Edge r)) (U : Finset (Node r)) : Finset (Edge r) := by
  classical
  exact S.filter (crossing U)

@[simp] theorem restrict_touches_mem {r : ℕ} {S : Finset (Edge r)} {U : Finset (Node r)} {e : Edge r} :
    e∈restrictTouches S U↔e∈S∧touches U e := by
  classical
  simp [restrictTouches]

@[simp] theorem restrict_crosses_mem {r : ℕ} {S : Finset (Edge r)} {U : Finset (Node r)} {e : Edge r} :
    e∈restrictCrosses S U↔e∈S∧crossing U e := by
  classical
  simp [restrictCrosses]

theorem opposite_same_cross_set {r : ℕ} (S : Finset (Edge r)) (U : Finset (Node r)) :
    restrictCrosses S (other U)=restrictCrosses S U := by
  ext e
  simp [opposite_same_crossing]

theorem restricted_degree_same {r : ℕ} (S : Finset (Edge r)) (U : Finset (Node r))
    (v : Node r) (hv : v∈U) : degree (restrictTouches S U) v=degree S v := by
  apply degree_depends_only_on_incident
  intro e hi
  simp [touch_incident hv hi]

structure CutSide {r : ℕ} (U : Finset (Node r)) where
  edges : Finset (Edge r)
  label : Edge r
  touches_side : ∀ e∈edges,touches U e
  original_degree_one : ∀ v∈U,degree edges v=1
  exactly_one_contracted_edge : restrictCrosses edges U={label}

structure CutParent {r : ℕ} (U : Finset (Node r)) where
  edges : Finset (Edge r)
  label : Edge r
  perfect : perfectSet edges
  exactly_one_cross : restrictCrosses edges U={label}

structure CutPair {r : ℕ} (U : Finset (Node r)) where
  left : CutSide U
  right : CutSide (other U)
  same_label : left.label=right.label

theorem CutSide.eq_fields {r : ℕ} {U : Finset (Node r)} {A B : CutSide U}
    (he : A.edges=B.edges) (hl : A.label=B.label) : A=B := by
  cases A
  cases B
  cases he
  cases hl
  rfl

theorem CutParent.eq_fields {r : ℕ} {U : Finset (Node r)} {A B : CutParent U}
    (he : A.edges=B.edges) (hl : A.label=B.label) : A=B := by
  cases A
  cases B
  cases he
  cases hl
  rfl

theorem CutPair.eq_fields {r : ℕ} {U : Finset (Node r)} {A B : CutPair U}
    (hl : A.left=B.left) (hr : A.right=B.right) : A=B := by
  cases A
  cases B
  cases hl
  cases hr
  rfl

theorem CutSide.selected_label {r : ℕ} {U : Finset (Node r)} (A : CutSide U) :
    A.label∈A.edges ∧ crossing U A.label := by
  rw [← restrict_crosses_mem,A.exactly_one_contracted_edge]
  exact Finset.mem_singleton_self _

theorem CutSide.crossed_eq_label {r : ℕ} {U : Finset (Node r)} (A : CutSide U) {e : Edge r}
    (he : e∈A.edges) (hc : crossing U e) : e=A.label := by
  have h := restrict_crosses_mem.mpr ⟨he,hc⟩
  rw [A.exactly_one_contracted_edge,Finset.mem_singleton] at h
  exact h

def takeSide {r : ℕ} {U : Finset (Node r)} (P : CutParent U) : CutSide U where
  edges := restrictTouches P.edges U
  label := P.label
  touches_side := fun _ h=>(restrict_touches_mem.mp h).2
  original_degree_one v hv := (restricted_degree_same P.edges U v hv).trans (P.perfect v)
  exactly_one_contracted_edge := by
    rw [← P.exactly_one_cross]
    ext e
    simp only [restrict_crosses_mem,restrict_touches_mem]
    constructor
    · rintro ⟨⟨h,_⟩,hc⟩
      exact ⟨h,hc⟩
    · rintro ⟨h,hc⟩
      have ht : touches U e := by
        rcases hc with ha|ha
        · exact Or.inl ha.1
        · exact Or.inr ha.2
      exact ⟨⟨h,ht⟩,hc⟩

def flipParent {r : ℕ} {U : Finset (Node r)} (P : CutParent U) : CutParent (other U) :=
  ⟨P.edges,P.label,P.perfect,(opposite_same_cross_set P.edges U).trans P.exactly_one_cross⟩

def splitPhysical {r : ℕ} {U : Finset (Node r)} (P : CutParent U) : CutPair U :=
  ⟨takeSide P,takeSide (flipParent P),rfl⟩

def unionPhysical {r : ℕ} {U : Finset (Node r)} (P : CutPair U) : Finset (Edge r) :=
  P.left.edges∪P.right.edges

theorem union_restrict_left {r : ℕ} {U : Finset (Node r)} (P : CutPair U) :
    restrictTouches (unionPhysical P) U=P.left.edges := by
  ext e
  simp only [restrict_touches_mem,unionPhysical,Finset.mem_union]
  constructor
  · rintro ⟨h|h,ht⟩
    · exact h
    · have hc := (double_touch_iff_crossing U e).mp ⟨ht,P.right.touches_side e h⟩
      have he := P.right.crossed_eq_label h ((opposite_same_crossing U e).mpr hc)
      rw [he,← P.same_label]
      exact P.left.selected_label.1
  · intro h
    exact ⟨Or.inl h,P.left.touches_side e h⟩

theorem union_restrict_right {r : ℕ} {U : Finset (Node r)} (P : CutPair U) :
    restrictTouches (unionPhysical P) (other U)=P.right.edges := by
  ext e
  simp only [restrict_touches_mem,unionPhysical,Finset.mem_union]
  constructor
  · rintro ⟨h|h,ht⟩
    · have hc := (double_touch_iff_crossing U e).mp ⟨P.left.touches_side e h,ht⟩
      have he := P.left.crossed_eq_label h hc
      rw [he,P.same_label]
      exact P.right.selected_label.1
    · exact h
  · intro h
    exact ⟨Or.inr h,P.right.touches_side e h⟩

theorem unionPhysical_perfect {r : ℕ} {U : Finset (Node r)} (P : CutPair U) :
    perfectSet (unionPhysical P) := by
  intro v
  by_cases h : v∈U
  · rw [← restricted_degree_same _ U v h,union_restrict_left]
    exact P.left.original_degree_one v h
  · have h' := (@other_mem r U v).mpr h
    rw [← restricted_degree_same _ (other U) v h',union_restrict_right]
    exact P.right.original_degree_one v h'

theorem unionPhysical_unique_cut {r : ℕ} {U : Finset (Node r)} (P : CutPair U) :
    restrictCrosses (unionPhysical P) U={P.left.label} := by
  ext e
  simp only [restrict_crosses_mem,unionPhysical,Finset.mem_union,Finset.mem_singleton]
  constructor
  · rintro ⟨h|h,hc⟩
    · exact P.left.crossed_eq_label h hc
    · exact (P.right.crossed_eq_label h ((opposite_same_crossing U e).mpr hc)).trans P.same_label.symm
  · rintro rfl
    exact ⟨Or.inl P.left.selected_label.1,P.left.selected_label.2⟩

def gluePhysical {r : ℕ} {U : Finset (Node r)} (P : CutPair U) : CutParent U :=
  ⟨unionPhysical P,P.left.label,unionPhysical_perfect P,unionPhysical_unique_cut P⟩

theorem glue_split_exact {r : ℕ} {U : Finset (Node r)} (P : CutParent U) :
    gluePhysical (splitPhysical P)=P := by
  apply CutParent.eq_fields
  swap
  · rfl
  · change restrictTouches P.edges U∪restrictTouches P.edges (other U)=P.edges
    ext e
    simp only [Finset.mem_union,restrict_touches_mem]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      by_cases hh : source e∈U
      · exact Or.inl ⟨h,Or.inl hh⟩
      · exact Or.inr ⟨h,Or.inl (other_mem.mpr hh)⟩

theorem split_glue_exact {r : ℕ} {U : Finset (Node r)} (P : CutPair U) :
    splitPhysical (gluePhysical P)=P := by
  apply CutPair.eq_fields
  · exact CutSide.eq_fields (union_restrict_left P) rfl
  · exact CutSide.eq_fields (union_restrict_right P) P.same_label

def physical_tight_cut_equiv {r : ℕ} (U : Finset (Node r)) : CutParent U ≃ CutPair U :=
  ⟨splitPhysical,gluePhysical,glue_split_exact,split_glue_exact⟩

theorem actual_zero_spoke_matching_in_tight_cut {r : ℕ} (hr : 2≤r) (m : Matching r)
    (i : Vertex r) (hm : m.partner≠i) :
    ∃ P : CutParent (shore i), P.edges=actualChosenEdges m := by
  have hc := actual_point_unique_cut hr m i hm
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hc
  exact ⟨⟨actualChosenEdges m,e,actual_chosen_perfect (by omega) m,he⟩,rfl⟩

#print axioms unionPhysical_perfect
#print axioms physical_tight_cut_equiv
#print axioms actual_zero_spoke_matching_in_tight_cut
end
end MFS.OddWheelLabelled
