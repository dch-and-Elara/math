import OddWheelActualSimpleAllRoots

/-! Original C339 labelled odd wheels. A matching is one actual simple
matching plus one actual label at each selected edge and none elsewhere.
This is also valid when a class is empty (a deleted edge). -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open MFS.OddWheelCurvature Finset
open scoped BigOperators
noncomputable section
variable {r : ℕ} {L : Edge r→Type*} [∀ e,Fintype (L e)]
abbrev Choices (L : Edge r→Type*) := ∀ e,Option (L e)

def used (m : Matching r) : Edge r→Bool
  | .inl i => decide (m.partner=i)
  | .inr i => m.rim i

def realizes (m : Matching r) (z : Choices L) : Prop :=
  ∀ e,(z e).isSome=used m e

structure LabelLaw (L : Edge r→Type*) [∀ e,Fintype (L e)] where
  weight : Matching r→Choices L→ℝ
  nonneg : ∀ m z,0≤weight m z
  total : (∑ m,∑ z,weight m z)=1
  support : ∀ m z,¬realizes m z→weight m z=0

def collapse (P : LabelLaw L) : Law r where
  weight m := ∑ z,P.weight m z
  nonneg m := Finset.sum_nonneg fun z _=>P.nonneg m z
  total := P.total

def rawLabelMass (w : Matching r→Choices L→ℝ) (e : Edge r) (a : L e) : ℝ := by
  classical
  exact ∑ m,∑ z,if z e=some a then w m z else 0
def labelMass (P : LabelLaw L) (e : Edge r) (a : L e) : ℝ := rawLabelMass P.weight e a
def labelEntropy (P : LabelLaw L) : ℝ := ∑ m,∑ z,f (P.weight m z)
def labelF (P : LabelLaw L) : ℝ := ∑ e,∑ a,f (labelMass P e a)
def labelW (P : LabelLaw L) (v : Node r) : ℝ := by
  classical
  exact ∑ e,if incident e v then 0 else ∑ a,b (labelMass P e a)

theorem label_mass_nonneg (P : LabelLaw L) (e : Edge r) (a : L e) :
    0≤labelMass P e a := by
  unfold labelMass rawLabelMass
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro z _
  split
  · exact P.nonneg m z
  · exact le_rfl

theorem actual_selected_mass (P : Law r) (e : Edge r) :
    edgeMass P e=∑ m,if used m e=true then P.weight m else 0 := by
  classical
  cases e with
  | inl i => simp [edgeMass,used,spoke]
  | inr i => rfl

theorem actual_label_total (P : LabelLaw L) (e : Edge r) :
    (∑ a : L e,labelMass P e a)=edgeMass (collapse P) e := by
  classical
  have hpt (m : Matching r) (z : Choices L) :
      (∑ a : L e, if z e=some a then P.weight m z else 0) =
        if used m e=true then P.weight m z else 0 := by
    by_cases hv : realizes m z
    · cases hz : z e with
      | none =>
        have h : used m e=false := by simpa only [hz,Option.isSome_none] using (hv e).symm
        simp [h]
      | some a =>
        have h : used m e=true := by simpa only [hz,Option.isSome_some] using (hv e).symm
        simp [h]
    · rw [P.support m z hv]
      simp
  unfold labelMass rawLabelMass
  rw [actual_selected_mass]
  calc
    _ = ∑ m,∑ z,∑ a : L e,if z e=some a then P.weight m z else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      exact Finset.sum_comm
    _ = ∑ m,∑ z : Choices L,if used m e=true then P.weight m z else 0 := by
      simp_rw [hpt]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : used m e=true <;> simp [collapse,h]

theorem selected_le_marginal (P : Law r) (m : Matching r) (e : Edge r) (h : used m e=true) :
    P.weight m≤edgeMass P e := by
  rw [actual_selected_mass]
  have h₁ : (if used m e=true then P.weight m else 0)≤
      ∑ z,if used z e=true then P.weight z else 0 := by
    apply Finset.single_le_sum (f:=fun z : Matching r=>if used z e=true then P.weight z else 0)
    · intro z _
      split
      · exact P.nonneg z
      · exact le_rfl
    · exact Finset.mem_univ m
  simpa only [h,if_true] using h₁

theorem collapse_edge_nonneg (P : LabelLaw L) (e : Edge r) : 0≤edgeMass (collapse P) e := by
  rw [← actual_label_total]
  exact Finset.sum_nonneg (fun i _=>label_mass_nonneg P e i)
theorem collapse_edge_at_most_one (P : LabelLaw L) (e : Edge r) :
    edgeMass (collapse P) e≤1 := by
  cases e with
  | inl i => exact spoke_le_one (collapse P) i
  | inr i => exact rim_mass_le_one (collapse P) i

theorem same_labels_same_collapsed_weights (P Q : LabelLaw L)
    (h : ∀ e (a : L e),labelMass Q e a=labelMass P e a) :
    (collapse Q).weight=(collapse P).weight := by
  apply law_weights_determined_by_spokes
  intro i
  change edgeMass (collapse Q) (.inl i)=edgeMass (collapse P) (.inl i)
  rw [← actual_label_total Q,← actual_label_total P]
  exact Finset.sum_congr rfl (fun a _=>h _ a)

theorem actual_label_W_dominates (P : LabelLaw L) (v : Node r) :
    W (collapse P) v≤labelW P v := by
  classical
  unfold W labelW
  apply Finset.sum_le_sum
  intro e _
  by_cases h : incident e v
  · simp [h]
  · rw [if_neg h,if_neg h,← actual_label_total P e]
    exact complement_subadditive Finset.univ (labelMass P e) (fun i _=>label_mass_nonneg P e i)
      ((actual_label_total P e).le.trans (collapse_edge_at_most_one P e))

#print axioms actual_label_total
#print axioms same_labels_same_collapsed_weights
#print axioms actual_label_W_dominates
end
end MFS.OddWheelLabelled
