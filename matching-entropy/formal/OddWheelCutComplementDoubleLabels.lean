import OddWheelPhysicalCutCharges

/-! The literal duplicated complement terms in L34 before excluding the
star at the contracted root. The same source cut label is counted once
in each unrooted child and once in the parent. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelRooted MFS.OddWheelCutLabelEntropy
open Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {U : Finset (Node r)}

local instance (U : Finset (Node r)) (e : Edge r) : Decidable (crossing U e) :=
  Classical.propDecidable _

theorem original_unrooted_complement_duplicates_only_cross_labels (P : CutLaw U) :
    (∑ e,b (childEdgeMass (leftLaw P) e))+(∑ e,b (childEdgeMass (rightLaw P) e)) =
      (∑ e,b (parentEdgeMass P e))+∑ e,b (band (fun A : CutSide U=>A.label) (leftLaw P) e) := by
  classical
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

#print axioms original_unrooted_complement_duplicates_only_cross_labels
end
end MFS.OddWheelLabelled
