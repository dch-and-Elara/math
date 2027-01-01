import OddWheelActualLabelledLaw

/-! Original L34 graph support: on the actual zero-spoke shore, each
positive-mass parent matching restricts to two literal labelled edge
collections sharing one crossing label, and their union recovers its
chosen edges. This is not yet the full converse for arbitrary child laws. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section

def pointLaw {r : ℕ} (m : Matching r) : Law r := by
  classical
  exact ⟨fun x=>if x=m then 1 else 0,fun x=>by change 0≤(if x=m then (1:ℝ) else 0); split <;> norm_num,by simp⟩

theorem point_actual_edge_mass {r : ℕ} (m : Matching r) (e : Edge r) :
    edgeMass (pointLaw m) e=if used m e=true then 1 else 0 := by
  classical
  rw [actual_selected_mass]
  calc
    _ = ∑ x : Matching r, if x=m then (if used m e=true then (1:ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x=m <;> by_cases h' : used x e=true <;> simp_all [pointLaw]
    _ = _ := by simp

def actualChosenEdges {r : ℕ} (m : Matching r) : Finset (Edge r) :=
  Finset.univ.filter fun e=>used m e=true

def actualSideEdges {r : ℕ} (m : Matching r) (U : Finset (Node r)) : Finset (Edge r) := by
  classical
  exact (actualChosenEdges m).filter fun e=>source e∈U ∨ target e∈U

def actualCrossEdges {r : ℕ} (m : Matching r) (U : Finset (Node r)) : Finset (Edge r) := by
  classical
  exact (actualChosenEdges m).filter fun e=>crossing U e

theorem actual_cuts_are_the_intersection {r : ℕ} (m : Matching r) (U : Finset (Node r)) :
    actualSideEdges m U ∩ actualSideEdges m (Finset.univ \ U)=actualCrossEdges m U := by
  classical
  ext e
  simp only [actualSideEdges,actualCrossEdges,Finset.mem_inter,Finset.mem_filter,
    Finset.mem_sdiff,Finset.mem_univ,true_and,crossing]
  constructor
  · rintro ⟨⟨hm,hL⟩,⟨_,hR⟩⟩
    exact ⟨hm,hL.elim
      (fun h₁=>hR.elim (fun h₂=>False.elim (h₂ h₁)) (fun h₂=>Or.inl ⟨h₁,h₂⟩))
      (fun h₁=>hR.elim (fun h₂=>Or.inr ⟨h₂,h₁⟩) (fun h₂=>False.elim (h₂ h₁)))⟩
  · rintro ⟨hm,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
    · exact ⟨⟨hm,Or.inl h₁⟩,⟨hm,Or.inr h₂⟩⟩
    · exact ⟨⟨hm,Or.inr h₂⟩,⟨hm,Or.inl h₁⟩⟩

theorem actual_sides_union {r : ℕ} (m : Matching r) (U : Finset (Node r)) :
    actualSideEdges m U ∪ actualSideEdges m (Finset.univ \ U)=actualChosenEdges m := by
  classical
  ext e
  simp only [actualSideEdges,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff,
    Finset.mem_univ,true_and]
  constructor
  · rintro (⟨he,_⟩|⟨he,_⟩) <;> exact he
  · intro he
    by_cases hu : source e∈U
    · exact Or.inl ⟨he,Or.inl hu⟩
    · exact Or.inr ⟨he,Or.inl hu⟩

theorem actual_point_unique_cut {r : ℕ} (hr : 2≤r) (m : Matching r) (i : Vertex r)
    (hp : m.partner≠i) : (actualCrossEdges m (shore i)).card=1 := by
  classical
  have hz : spoke (pointLaw m) i=0 := by
    rw [spoke_weight]
    have h : canonical i≠m := fun h=>hp (congrArg Matching.partner h).symm
    simp [pointLaw,h]
  have hc := (original_L32_boundary hr (pointLaw m) i hz).2.2.2.2.1
  have hcast : crossingMass (pointLaw m) (shore i)=((actualCrossEdges m (shore i)).card:ℝ) := by
    unfold crossingMass
    have hsum : (∑ e ∈ actualCrossEdges m (shore i),(1:ℝ)) =
      ((actualCrossEdges m (shore i)).card:ℝ) := by simp
    rw [← hsum]
    simp only [actualCrossEdges,actualChosenEdges,Finset.sum_filter,point_actual_edge_mass]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : crossing (shore i) e <;> by_cases h₂ : used m e=true <;> simp [h₁,h₂]
  rw [hcast] at hc
  exact_mod_cast hc

theorem actual_positive_choice_restrictions {r : ℕ} (hr : 2≤r) (P : Law r) (m : Matching r)
    (i : Vertex r) (hz : spoke P i=0) (hm : 0<P.weight m) :
    ∃! e : Edge r, e∈actualSideEdges m (shore i) ∧
      e∈actualSideEdges m (Finset.univ \ shore i) := by
  classical
  have hp : m.partner≠i := by
    intro hh
    have he := (matchingEquiv r).symm_apply_apply m
    change canonical m.partner=m at he
    rw [hh] at he
    rw [spoke_weight,he] at hz
    exact hm.ne' hz
  have hc := actual_point_unique_cut hr m i hp
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hc
  have hs := actual_cuts_are_the_intersection m (shore i)
  rw [he] at hs
  refine ⟨e,?_,?_⟩
  · have hx : e∈({e} : Finset (Edge r)) := Finset.mem_singleton_self e
    rw [← hs,Finset.mem_inter] at hx
    exact hx
  · intro j hj
    have h' := Finset.mem_inter.mpr hj
    rw [hs,Finset.mem_singleton] at h'
    exact h'

#print axioms actual_cuts_are_the_intersection
#print axioms actual_sides_union
#print axioms actual_point_unique_cut
#print axioms actual_positive_choice_restrictions
end
end MFS.OddWheelLabelled
