import OddWheelCutContractionGeometry

/-! Physical geometry of original L34 beyond arbitrary labeled cuts.
Explicit cyclic relabeling of any chosen center and the actual classification
of surviving rim labels, and exact identification only of the three
contracted vertices. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
noncomputable section

def nodeRotate {r : ℕ} (s : Vertex r) : Node r ≃ Node r := Equiv.optionCongr (rotate s)
def edgeRotate {r : ℕ} (s : Vertex r) : Edge r ≃ Edge r := Equiv.sumCongr (rotate s) (rotate s)

theorem physical_rotation_endpoints {r : ℕ} (s : Vertex r) (e : Edge r) :
    source (edgeRotate s e)=nodeRotate s (source e) ∧
    target (edgeRotate s e)=nodeRotate s (target e) := by
  cases e with
  | inl i => exact ⟨rfl,rfl⟩
  | inr i =>
    refine ⟨rfl,?_⟩
    exact congrArg some (rotate_next s i).symm

theorem physical_rotation_shore {r : ℕ} (s i : Vertex r) :
    (shore i).image (nodeRotate s)=shore (rotate s i) := by
  classical
  change ({some (pred i),some i,some (next i)} : Finset (Node r)).image
    (fun v=>Option.map (rotate s) v) =
      {some (pred (rotate s i)),some (rotate s i),some (next (rotate s i))}
  simp only [Finset.image_insert,Finset.image_singleton,Option.map_some,rotate_pred,rotate_next]

theorem arbitrary_shore_from_center_one {q : ℕ} (i : Vertex (q+1)) :
    ∃ s : Vertex (q+1), rotate s (parent1 q)=i ∧
      (shore (parent1 q)).image (nodeRotate s)=shore i ∧
      ∀ e : Edge (q+1),source (edgeRotate s e)=nodeRotate s (source e) ∧
        target (edgeRotate s e)=nodeRotate s (target e) := by
  let s := i-parent1 q
  have hs : rotate s (parent1 q)=i := by change parent1 q+(i-parent1 q)=i; abel
  refine ⟨s,hs,?_ ,physical_rotation_endpoints s⟩
  rw [physical_rotation_shore,hs]

theorem outside_only_identifies_three {q : ℕ} (i j : Vertex (q+1)) :
    outerRim i=outerRim j↔i=j∨(i.val≤2∧j.val≤2) := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change i.val-2=j.val-2 at he
    by_cases hi : i.val≤2
    · exact Or.inr ⟨hi,by omega⟩
    · exact Or.inl (Fin.ext (by omega))
  · rintro (rfl|⟨hi,hj⟩)
    · rfl
    · exact ((outer_rim_merge i).mpr hi).trans ((outer_rim_merge j).mpr hj).symm

theorem outside_has_exact_rim_labels {q : ℕ} (hq : 1≤q) (i : Vertex (q+1)) :
    touches (other (shore (parent1 q))) (.inr i)↔(2:ℕ)≤Fin.val i := by
  have hc : touches (other (shore (parent1 q))) (.inr i) ↔
      ¬innerEdge (shore (parent1 q)) (.inr i) := by
    simp only [touches,innerEdge,other_mem]
    tauto
  rw [hc,three_shore_inner_rim (show 2≤q+1 by omega),pred_parent1]
  constructor
  · intro h
    have h₀ : i.val≠0 := fun hh=>h (Or.inl (Fin.ext hh))
    have h₁ : i.val≠1 := fun hh=>h (Or.inr (Fin.ext hh))
    omega
  · intro h he
    rcases he with he|he
    · have h₀ := congrArg Fin.val he
      change i.val=0 at h₀
      omega
    · have h₁ := congrArg Fin.val he
      change i.val=1 at h₁
      omega

theorem outside_retain_every_spoke {q : ℕ} (i : Vertex (q+1)) :
    touches (other (shore (parent1 q))) (.inl i) :=
  Or.inl (other_mem.mpr (hub_not_mem_shore _))

theorem outside_actual_rim_bijection {q : ℕ} (hq : 1≤q) (k : Vertex q) :
    ∃! i : Vertex (q+1),touches (other (shore (parent1 q))) (.inr i) ∧ outerRim i=k := by
  simp only [outside_has_exact_rim_labels hq]
  exact exact_survivor_label k

#print axioms arbitrary_shore_from_center_one
#print axioms outside_only_identifies_three
#print axioms outside_has_exact_rim_labels
#print axioms outside_actual_rim_bijection
end
end MFS.OddWheelLabelled
