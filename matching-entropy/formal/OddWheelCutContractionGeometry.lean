import OddWheelActualSimpleInduction
import OddWheelPhysicalCutEquiv

/-! Exact label geometry of the original three-rim-vertex contraction.
Normalizing the center to 1 loses no cyclic incidence; every surviving
physical label has its actual pair of endpoints after contraction. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
noncomputable section

theorem rotate_next {r : ℕ} (s i : Vertex r) : rotate s (next i)=next (rotate s i) := by
  have h := rotate_pred s (next i)
  rw [pred_next] at h
  have h' := congrArg next h
  rw [next_pred] at h'
  exact h'.symm

def outerRim {q : ℕ} (i : Vertex (q+1)) : Vertex q :=
  ⟨i.val-2,by have h:=i.isLt; omega⟩

def outerNode {q : ℕ} : Node (q+1)→Node q
  | none => none
  | some i => some (outerRim i)

theorem outer_rim_lift {q : ℕ} (i : Vertex q) : outerRim (childRimLift i)=i := by
  apply Fin.ext
  change i.val+1+1-2=i.val
  omega

theorem outer_rim_merge {q : ℕ} (i : Vertex (q+1)) : outerRim i=zero q ↔ i.val≤2 := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change i.val-2=0 at he
    omega
  · intro h
    apply Fin.ext
    change i.val-2=0
    omega

theorem outer_next_of_survivor {q : ℕ} (i : Vertex (q+1)) (hi : (2:ℕ) ≤ Fin.val i) :
    outerRim (next i)=next (outerRim i) := by
  have hh := i.isLt
  apply Fin.ext
  change (if i.val=2*(q+1) then 0 else i.val+1)-2=
    (if i.val-2=2*q then 0 else i.val-2+1)
  split <;> split <;> omega

theorem outer_spoke_endpoints {q : ℕ} (i : Vertex (q+1)) :
    outerNode (source (.inl i))=source (.inl (outerRim i)) ∧
    outerNode (target (.inl i))=target (.inl (outerRim i)) := ⟨rfl,rfl⟩

theorem outer_rim_endpoints {q : ℕ} (i : Vertex (q+1)) (hi : (2:ℕ) ≤ Fin.val i) :
    outerNode (source (.inr i))=source (.inr (outerRim i)) ∧
    outerNode (target (.inr i))=target (.inr (outerRim i)) :=
  ⟨rfl,congrArg some (outer_next_of_survivor i hi)⟩

theorem exact_survivor_label {q : ℕ} (k : Vertex q) :
    ∃! i : Vertex (q+1),(2:ℕ) ≤ Fin.val i ∧ outerRim i=k := by
  refine ⟨childRimLift k,⟨?_,outer_rim_lift k⟩,?_⟩
  · change (2:ℕ)≤k.val+1+1
    omega
  · intro i ⟨hi,hk⟩
    have hh := congrArg Fin.val hk
    change i.val-2=k.val at hh
    apply Fin.ext
    change i.val=k.val+1+1
    omega

def insideNode {q : ℕ} : Node (q+1)→Node 1
  | none => none
  | some i => if h : i.val<3 then some ⟨i.val,h⟩ else none

theorem next_parent1 {q : ℕ} : next (parent1 q)=parent2 q := by
  apply Fin.ext
  change (if 1=2*(q+1) then 0 else 1+1)=2
  rw [if_neg (by omega)]

theorem inside_node_retained {q : ℕ} (v : Node (q+1)) :
    insideNode v≠none ↔ v∈shore (parent1 q) := by
  cases v with
  | none => simp [insideNode,hub_not_mem_shore]
  | some i =>
    rw [rim_mem_shore,pred_parent1,next_parent1]
    have he : i.val<3 ↔ i=parent0 q∨i=parent1 q∨i=parent2 q := by
      constructor
      · intro hi
        have h : i.val=0∨i.val=1∨i.val=2 := by omega
        rcases h with h|h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      · rintro (rfl|rfl|rfl)
        · exact (show (0:ℕ)<3 by decide)
        · exact (show (1:ℕ)<3 by decide)
        · exact (show (2:ℕ)<3 by decide)
    rw [← he]
    unfold insideNode
    by_cases h : i.val<3 <;> simp [h]

theorem inside_injective_on_shore {q : ℕ} (u v : Node (q+1))
    (hu : u∈shore (parent1 q)) (hv : v∈shore (parent1 q)) (he : insideNode u=insideNode v) :
    u=v := by
  cases u with
  | none => exact False.elim (hub_not_mem_shore _ hu)
  | some i =>
    cases v with
    | none => exact False.elim (hub_not_mem_shore _ hv)
    | some j =>
      have hi : i.val<3 := by
        by_contra h
        exact ((inside_node_retained _).mpr hu) (by simp [insideNode,h])
      have hj : j.val<3 := by
        by_contra h
        exact ((inside_node_retained _).mpr hv) (by simp [insideNode,h])
      simp only [insideNode,dif_pos hi,dif_pos hj,Option.some.injEq] at he ⊢
      exact Fin.ext (congrArg (fun x : Vertex 1=>x.val) he)

theorem insideNode_surjective (q : ℕ) : Function.Surjective (@insideNode q) := by
  intro v
  cases v with
  | none => exact ⟨none,rfl⟩
  | some i =>
    have hi := i.isLt
    let j : Vertex (q+1) := ⟨i.val,by omega⟩
    refine ⟨some j,?_⟩
    have hj : j.val<3 := hi
    change (if h : j.val<3 then some (⟨j.val,h⟩ : Vertex 1) else none)=some i
    rw [dif_pos hj]

theorem inside_no_loop {q : ℕ} (e : Edge (q+1)) (hT : touches (shore (parent1 q)) e) :
    insideNode (source e)≠insideNode (target e) := by
  have hN : source e≠target e := by
    cases e with
    | inl i => intro h; cases h
    | inr i => exact fun h=>next_ne (by omega) i (Option.some.inj h).symm
  intro he
  have hS : source e∈shore (parent1 q) := by
    rcases hT with h|h
    · exact h
    · exact (inside_node_retained _).mp (fun hh=>((inside_node_retained _).mpr h) (he.symm.trans hh))
  have hD : target e∈shore (parent1 q) :=
    (inside_node_retained _).mp (fun hh=>((inside_node_retained _).mpr hS) (he.trans hh))
  exact hN (inside_injective_on_shore _ _ hS hD he)

theorem K4_all_actual_pairs : ∀ u v : Node 1,u≠v→∃! e : Edge 1,
    (source e=u∧target e=v)∨(source e=v∧target e=u) := by
  unfold ExistsUnique
  decide

theorem inside_edge_is_K4_class {q : ℕ} (e : Edge (q+1)) (hT : touches (shore (parent1 q)) e) :
    ∃! a : Edge 1,
      (source a=insideNode (source e) ∧ target a=insideNode (target e)) ∨
      (source a=insideNode (target e) ∧ target a=insideNode (source e)) :=
  K4_all_actual_pairs _ _ (inside_no_loop e hT)

#print axioms rotate_next
#print axioms outer_rim_endpoints
#print axioms exact_survivor_label
#print axioms insideNode_surjective
#print axioms inside_edge_is_K4_class
end
end MFS.OddWheelLabelled
