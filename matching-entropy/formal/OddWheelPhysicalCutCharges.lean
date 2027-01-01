import OddWheelPhysicalCutLaws
import OddWheelActualSimpleAllRoots

/-! L34 literal edge-label marginal and rooted charge readback across the
physical cut. No duplicate label is forgotten in the cancellation. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open MFS.OddWheelCutLabelEntropy
open Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {U : Finset (Node r)}

local instance (e : Edge r) (v : Node r) : Decidable (incident e v) :=
  Classical.propDecidable _
local instance (S : Finset (Node r)) (e : Edge r) : Decidable (crossing S e) :=
  Classical.propDecidable _

def parentEdgeMass (P : CutLaw U) (e : Edge r) : ℝ := ∑ S,if e∈S.edges then P.w S else 0

def childEdgeMass (p : CutSide U→ℝ) (e : Edge r) : ℝ := ∑ S,if e∈S.edges then p S else 0

def leftLaw (P : CutLaw U) : CutSide U→ℝ := row (readPhysicalWeight P.w)
def rightLaw (P : CutLaw U) : CutSide (other U)→ℝ := col (readPhysicalWeight P.w)

theorem parent_edge_reads_left (P : CutLaw U) (e : Edge r) (h : touches U e) :
    parentEdgeMass P e=childEdgeMass (leftLaw P) e := by
  classical
  let w := fun S : CutParent U=>if e∈S.edges then P.w S else 0
  have hh (a : CutSide U) (b : CutSide (other U)) :
      readPhysicalWeight w a b=if e∈a.edges then readPhysicalWeight P.w a b else 0 := by
    by_cases he : a.label=b.label
    · let C : CutPair U := ⟨a,b,he⟩
      have hm : e∈(gluePhysical C).edges ↔ e∈a.edges := by
        change e∈unionPhysical C ↔ e∈C.left.edges
        rw [← union_restrict_left C,restrict_touches_mem,and_iff_left h]
      simp only [readPhysicalWeight,dif_pos he]
      change (if e∈(gluePhysical C).edges then P.w (gluePhysical C) else 0)=
        if e∈a.edges then P.w (gluePhysical C) else 0
      simp only [hm]
    · simp [readPhysicalWeight,he]
  have hsum := readPhysical_sum w id rfl
  change (∑ a,∑ b,readPhysicalWeight w a b) = parentEdgeMass P e at hsum
  rw [← hsum]
  unfold childEdgeMass leftLaw row
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [hh]
  by_cases he : e∈a.edges <;> simp [he]

theorem parent_edge_reads_right (P : CutLaw U) (e : Edge r) (h : touches (other U) e) :
    parentEdgeMass P e=childEdgeMass (rightLaw P) e := by
  classical
  let w := fun S : CutParent U=>if e∈S.edges then P.w S else 0
  have hh (a : CutSide U) (b : CutSide (other U)) :
      readPhysicalWeight w a b=if e∈b.edges then readPhysicalWeight P.w a b else 0 := by
    by_cases he : a.label=b.label
    · let C : CutPair U := ⟨a,b,he⟩
      have hm : e∈(gluePhysical C).edges ↔ e∈b.edges := by
        change e∈unionPhysical C ↔ e∈C.right.edges
        rw [← union_restrict_right C,restrict_touches_mem,and_iff_left h]
      simp only [readPhysicalWeight,dif_pos he]
      change (if e∈(gluePhysical C).edges then P.w (gluePhysical C) else 0)=
        if e∈b.edges then P.w (gluePhysical C) else 0
      simp only [hm]
    · simp [readPhysicalWeight,he]
  have hsum := readPhysical_sum w id rfl
  change (∑ a,∑ b,readPhysicalWeight w a b)=parentEdgeMass P e at hsum
  rw [← hsum,Finset.sum_comm]
  unfold childEdgeMass rightLaw col
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [hh]
  by_cases he : e∈b.edges <;> simp [he]

theorem child_edge_zero_if_absent (p : CutSide U→ℝ) (e : Edge r) (h : ¬touches U e) :
    childEdgeMass p e=0 := by
  unfold childEdgeMass
  apply Finset.sum_eq_zero
  intro S _
  exact if_neg (fun he=>h (S.touches_side _ he))

theorem parent_cut_label_reads (P : CutLaw U) (e : Edge r) :
    band (fun A : CutSide U=>A.label) (leftLaw P) e=
      if crossing U e then parentEdgeMass P e else 0 := by
  classical
  by_cases h : crossing U e
  · have hT := ((double_touch_iff_crossing U e).mpr h).1
    rw [if_pos h,parent_edge_reads_left P e hT]
    unfold band childEdgeMass
    apply Finset.sum_congr rfl
    intro S _
    have he : S.label=e↔e∈S.edges :=
      ⟨fun he=>he ▸ S.selected_label.1,fun he=>(S.crossed_eq_label he h).symm⟩
    by_cases hn : e∈S.edges <;> simp [hn,he]
  · rw [if_neg h]
    unfold band
    apply Finset.sum_eq_zero
    intro S _
    have hn : S.label≠e := by
      intro he
      apply h
      rw [← he]
      exact S.selected_label.2
    simp [hn]

theorem cuts_have_a_touch {r : ℕ} (U : Finset (Node r)) (e : Edge r) :
    touches U e∨touches (other U) e := by
  classical
  by_cases h : source e∈U
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (other_mem.mpr h))

theorem exact_label_F_double_count (P : CutLaw U) :
    (∑ e,f (childEdgeMass (leftLaw P) e))+(∑ e,f (childEdgeMass (rightLaw P) e)) =
      (∑ e,f (parentEdgeMass P e))+ent (band (fun A : CutSide U=>A.label) (leftLaw P)) := by
  classical
  change (∑ e,f (childEdgeMass (leftLaw P) e))+(∑ e,f (childEdgeMass (rightLaw P) e)) =
    (∑ e,f (parentEdgeMass P e))+∑ e,f (band (fun A : CutSide U=>A.label) (leftLaw P) e)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [parent_cut_label_reads P e]
  by_cases hl : touches U e
  · by_cases hr : touches (other U) e
    · have hc := (double_touch_iff_crossing U e).mp ⟨hl,hr⟩
      rw [← parent_edge_reads_left P e hl,← parent_edge_reads_right P e hr,if_pos hc]
    · have hc : ¬crossing U e := fun h=>hr ((double_touch_iff_crossing U e).mpr h).2
      rw [← parent_edge_reads_left P e hl,child_edge_zero_if_absent _ e hr,if_neg hc]
  · have hr := (cuts_have_a_touch U e).resolve_left hl
    have hc : ¬crossing U e := fun h=>hl ((double_touch_iff_crossing U e).mpr h).1
    rw [child_edge_zero_if_absent _ e hl,← parent_edge_reads_right P e hr,if_neg hc]
    exact add_comm _ _

theorem exact_rooted_complement_split (P : CutLaw U) (v : Node r) (hv : v∈other U) :
    (∑ e,if incident e v then 0 else b (parentEdgeMass P e)) =
      (∑ e,if crossing U e then 0 else b (childEdgeMass (leftLaw P) e))+
        ∑ e,if incident e v then 0 else b (childEdgeMass (rightLaw P) e) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : touches U e
  · by_cases hr : touches (other U) e
    · have hc := (double_touch_iff_crossing U e).mp ⟨hl,hr⟩
      rw [if_pos hc,← parent_edge_reads_right P e hr,zero_add]
    · have hc : ¬crossing U e := fun h=>hr ((double_touch_iff_crossing U e).mpr h).2
      have hn : ¬incident e v := fun h=>hr (touch_incident hv h)
      rw [if_neg hc,← parent_edge_reads_left P e hl,child_edge_zero_if_absent _ e hr,complement_zero]
      simp [hn]
  · have hr := (cuts_have_a_touch U e).resolve_left hl
    have hc : ¬crossing U e := fun h=>hl ((double_touch_iff_crossing U e).mpr h).1
    rw [if_neg hc,child_edge_zero_if_absent _ e hl,complement_zero,zero_add,
      ← parent_edge_reads_right P e hr]

theorem deficit_split_at_physical_transport (P : CutLaw U) {H : ℝ}
    (hH : H=ent (leftLaw P)+ent (rightLaw P)-
      ent (band (fun A : CutSide U=>A.label) (leftLaw P))) :
    (∑ e,f (parentEdgeMass P e))-H =
      ((∑ e,f (childEdgeMass (leftLaw P) e))-ent (leftLaw P))+
      ((∑ e,f (childEdgeMass (rightLaw P) e))-ent (rightLaw P)) := by
  linarith only [hH,exact_label_F_double_count P]

#print axioms parent_edge_reads_left
#print axioms parent_edge_reads_right
#print axioms exact_label_F_double_count
#print axioms exact_rooted_complement_split
#print axioms deficit_split_at_physical_transport
end
end MFS.OddWheelLabelled
