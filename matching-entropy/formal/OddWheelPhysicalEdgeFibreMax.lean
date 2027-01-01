import OddWheelPhysicalCutCharges

/-! The actual finite edge-marginal fibres on the two contracted graphs.
Both maxima exist by compactness; their common labelled marginal follows
from the literal crossing edges and they glue to a greatest parent entropy. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelRooted
open MFS.OddWheelCutLabelEntropy
open Finset Set
open scoped BigOperators
noncomputable section
variable {r : ℕ} {U : Finset (Node r)}

local instance (S : Finset (Node r)) (e : Edge r) : Decidable (crossing S e) :=
  Classical.propDecidable _

def sideFibre (p₀ : CutSide U→ℝ) : Set (CutSide U→ℝ) :=
  ({p | ∀ a,0≤p a} ∩ {p | (∑ a,p a)=1}) ∩
    ⋂ e : Edge r,{p | childEdgeMass p e=childEdgeMass p₀ e}

theorem side_fibre_mem {p p₀ : CutSide U→ℝ} :
    p∈sideFibre p₀ ↔ (∀ a,0≤p a) ∧ (∑ a,p a)=1 ∧
      ∀ e,childEdgeMass p e=childEdgeMass p₀ e := by
  simp only [sideFibre,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,and_assoc]

theorem side_mass_continuous (e : Edge r) :
    Continuous (fun p : CutSide U→ℝ=>childEdgeMass p e) := by
  unfold childEdgeMass
  apply continuous_finsetSum
  intro a _
  by_cases h : e∈a.edges
  · simpa only [h,if_true] using (continuous_apply a : Continuous (fun p : CutSide U→ℝ=>p a))
  · simp [h,continuous_const]

theorem compact_side_fibre (p₀ : CutSide U→ℝ) : IsCompact (sideFibre p₀) := by
  have hc₁ : IsClosed {p : CutSide U→ℝ | ∀ a,0≤p a} := by
    have he : {p : CutSide U→ℝ | ∀ a,0≤p a} =
        ⋂ a : CutSide U, {p : CutSide U→ℝ | 0≤p a} := by ext p; simp
    rw [he]
    exact isClosed_iInter fun a=>isClosed_le continuous_const (continuous_apply a)
  have hc₂ : IsClosed {p : CutSide U→ℝ | (∑ a,p a)=1} :=
    isClosed_eq (continuous_finsetSum _ (fun a _=>continuous_apply a)) continuous_const
  have hc₃ : IsClosed (⋂ e : Edge r,{p : CutSide U→ℝ | childEdgeMass p e=childEdgeMass p₀ e}) :=
    isClosed_iInter (fun e=>isClosed_eq (side_mass_continuous (U:=U) e) continuous_const)
  have hclosed : IsClosed (sideFibre p₀) := (hc₁.inter hc₂).inter hc₃
  have hbox : sideFibre p₀ ⊆ Set.univ.pi (fun _ : CutSide U=>Set.Icc (0:ℝ) 1) := by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := side_fibre_mem.mp hp
    apply Set.mem_pi.mpr
    intro a _
    exact ⟨h₁ a,(Finset.single_le_sum (f:=p) (fun b _=>h₁ b) (mem_univ a)).trans_eq h₂⟩
  exact (isCompact_univ_pi fun _=>isCompact_Icc).of_isClosed_subset hclosed hbox

theorem side_entropy_max_exists (p₀ : CutSide U→ℝ) (hn : ∀ a,0≤p₀ a) (ht : ∑ a,p₀ a=1) :
    ∃ p∈sideFibre p₀,IsMaxOn ent (sideFibre p₀) p := by
  have hc : Continuous (fun p : CutSide U→ℝ=>ent p) :=
    continuous_finsetSum _ (fun a _=>Real.continuous_negMulLog.comp (continuous_apply a))
  exact (compact_side_fibre p₀).exists_isMaxOn ⟨p₀,side_fibre_mem.mpr ⟨hn,ht,fun _=>rfl⟩⟩ hc.continuousOn

theorem side_band_is_label_edge (p : CutSide U→ℝ) (e : Edge r) :
    band (fun A : CutSide U=>A.label) p e=
      if crossing U e then childEdgeMass p e else 0 := by
  classical
  by_cases h : crossing U e
  · rw [if_pos h]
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

theorem child_band_same_on_fibre {p p₀ : CutSide U→ℝ} (h : p∈sideFibre p₀) (e : Edge r) :
    band (fun A : CutSide U=>A.label) p e=band CutSide.label p₀ e := by
  rw [side_band_is_label_edge,side_band_is_label_edge,(side_fibre_mem.mp h).2.2 e]

theorem same_physical_labels (P : CutLaw U) (e : Edge r) :
    band (fun A : CutSide U=>A.label) (leftLaw P) e =
      band (fun B : CutSide (other U)=>B.label) (rightLaw P) e := by
  simp only [side_band_is_label_edge,opposite_same_crossing]
  by_cases h : crossing U e
  · have hs := (double_touch_iff_crossing U e).mpr h
    rw [if_pos h,if_pos h,← parent_edge_reads_left P e hs.1,← parent_edge_reads_right P e hs.2]
  · simp [h]

theorem leftLaw_nonneg (P : CutLaw U) (a : CutSide U) : 0≤leftLaw P a :=
  Finset.sum_nonneg (fun b _=>readPhysical_nonneg P a b)
theorem rightLaw_nonneg (P : CutLaw U) (b : CutSide (other U)) : 0≤rightLaw P b :=
  Finset.sum_nonneg (fun a _=>readPhysical_nonneg P a b)
theorem leftLaw_total (P : CutLaw U) : (∑ a,leftLaw P a)=1 := readPhysical_total P
theorem rightLaw_total (P : CutLaw U) : (∑ b,rightLaw P b)=1 := by
  unfold rightLaw col
  rw [Finset.sum_comm]
  exact readPhysical_total P

def sameParentEdges (P Q : CutLaw U) : Prop :=
  ∀ e,parentEdgeMass Q e=parentEdgeMass P e

theorem same_parent_to_same_sides (P Q : CutLaw U) (h : sameParentEdges P Q) :
    leftLaw Q∈sideFibre (leftLaw P) ∧ rightLaw Q∈sideFibre (rightLaw P) := by
  constructor
  · refine side_fibre_mem.mpr ⟨leftLaw_nonneg Q,leftLaw_total Q,fun e=>?_⟩
    by_cases ht : touches U e
    · rw [← parent_edge_reads_left Q e ht,← parent_edge_reads_left P e ht]
      exact h e
    · rw [child_edge_zero_if_absent _ e ht,child_edge_zero_if_absent _ e ht]
  · refine side_fibre_mem.mpr ⟨rightLaw_nonneg Q,rightLaw_total Q,fun e=>?_⟩
    by_cases ht : touches (other U) e
    · rw [← parent_edge_reads_right Q e ht,← parent_edge_reads_right P e ht]
      exact h e
    · rw [child_edge_zero_if_absent _ e ht,child_edge_zero_if_absent _ e ht]

theorem same_sides_to_same_parent (P Q : CutLaw U)
    (hL : leftLaw Q∈sideFibre (leftLaw P)) (hR : rightLaw Q∈sideFibre (rightLaw P)) :
    sameParentEdges P Q := by
  intro e
  rcases cuts_have_a_touch U e with h|h
  · rw [parent_edge_reads_left Q e h,parent_edge_reads_left P e h]
    exact (side_fibre_mem.mp hL).2.2 e
  · rw [parent_edge_reads_right Q e h,parent_edge_reads_right P e h]
    exact (side_fibre_mem.mp hR).2.2 e

theorem actual_physical_fibre_max (P : CutLaw U) :
    ∃ Q : CutLaw U, sameParentEdges P Q ∧
      IsGreatest {H : ℝ | ∃ T : CutLaw U,sameParentEdges P T ∧ physicalCutEntropy T=H}
        (physicalCutEntropy Q) ∧
      IsMaxOn ent (sideFibre (leftLaw P)) (leftLaw Q) ∧
      IsMaxOn ent (sideFibre (rightLaw P)) (rightLaw Q) ∧
      physicalCutEntropy Q=ent (leftLaw Q)+ent (rightLaw Q)-
        ent (band (fun A : CutSide U=>A.label) (leftLaw Q)) := by
  classical
  obtain ⟨p,hp,hpmax⟩ := side_entropy_max_exists (leftLaw P) (leftLaw_nonneg P) (leftLaw_total P)
  obtain ⟨q,hq,hqmax⟩ := side_entropy_max_exists (rightLaw P) (rightLaw_nonneg P) (rightLaw_total P)
  let w := band (fun A : CutSide U=>A.label) (leftLaw P)
  have hw (e : Edge r) : 0≤w e := by
    apply Finset.sum_nonneg
    intro a _
    split
    · exact leftLaw_nonneg P a
    · exact le_rfl
  have hPB : ∀ e,band (fun A : CutSide U=>A.label) p e=w e := child_band_same_on_fibre hp
  have hQB (e : Edge r) : band (fun A : CutSide (other U)=>A.label) q e=w e :=
    (child_band_same_on_fibre hq e).trans (same_physical_labels P e).symm
  obtain ⟨Q,hRow,hCol,hH⟩ :=
    (physical_tight_cut_max_entropy p q w (side_fibre_mem.mp hp).1 (side_fibre_mem.mp hq).1 hw
      hPB hQB (side_fibre_mem.mp hp).2.1).1
  have hL : leftLaw Q=p := funext hRow
  have hR : rightLaw Q=q := funext hCol
  have hsL : leftLaw Q∈sideFibre (leftLaw P) := by rwa [hL]
  have hsR : rightLaw Q∈sideFibre (rightLaw P) := by rwa [hR]
  have hSame := same_sides_to_same_parent P Q hsL hsR
  refine ⟨Q,hSame,⟨⟨Q,hSame,rfl⟩,?_⟩,?_,?_,?_⟩
  · rintro H ⟨T,hT,rfl⟩
    obtain ⟨hLT,hRT⟩ := same_parent_to_same_sides P T hT
    have hTL := child_band_same_on_fibre hLT
    have hTR (e : Edge r) : band (fun A : CutSide (other U)=>A.label) (rightLaw T) e=w e :=
      (child_band_same_on_fibre hRT e).trans (same_physical_labels P e).symm
    have hhere : physicalCutEntropy T≤ent (leftLaw T)+ent (rightLaw T)-ent w :=
      (physical_tight_cut_max_entropy (leftLaw T) (rightLaw T) w (leftLaw_nonneg T)
        (rightLaw_nonneg T) hw hTL hTR (leftLaw_total T)).2
        ⟨T,(fun _=>rfl),(fun _=>rfl),rfl⟩
    have h₁ := hpmax hLT
    have h₂ := hqmax hRT
    change ent (leftLaw T)≤ent p at h₁
    change ent (rightLaw T)≤ent q at h₂
    exact hhere.trans (by rw [hH]; linarith only [h₁,h₂])
  · rwa [hL]
  · rwa [hR]
  · rw [hL,hR,hH]
    have hh : band (fun A : CutSide U=>A.label) p=w := funext hPB
    rw [hh]

#print axioms compact_side_fibre
#print axioms side_entropy_max_exists
#print axioms same_physical_labels
#print axioms same_sides_to_same_parent
#print axioms actual_physical_fibre_max
end
end MFS.OddWheelLabelled
