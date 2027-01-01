import OddWheelActualCutSupport

/-! Literal physical edge-set bijection for the finite wheel. The
incidence equations defining the earlier exact Matching are derived in
both directions, with no feasibility premise beyond incidence one. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section

local instance {r : ℕ} (e : Edge r) (v : Node r) : Decidable (incident e v) :=
  Classical.propDecidable _

def degree {r : ℕ} (S : Finset (Edge r)) (v : Node r) : ℝ := by
  classical
  exact ∑ e ∈ S,if incident e v then 1 else 0

def perfectSet {r : ℕ} (S : Finset (Edge r)) : Prop :=
  ∀ v,degree S v=1

theorem degree_as_full_sum {r : ℕ} (S : Finset (Edge r)) (v : Node r) :
    degree S v=∑ e,if e∈S then (if incident e v then 1 else 0) else 0 := by
  classical
  have hs : (Finset.univ.filter fun e : Edge r=>e∈S)=S := by ext e; simp
  unfold degree
  calc
    _ = ∑ e ∈ (Finset.univ.filter fun e : Edge r=>e∈S),if incident e v then (1:ℝ) else 0 := by rw [hs]
    _ = _ := by rw [Finset.sum_filter]

theorem degree_depends_only_on_incident {r : ℕ} {S T : Finset (Edge r)} (v : Node r)
    (h : ∀ e,incident e v→(e∈S↔e∈T)) : degree S v=degree T v := by
  classical
  rw [degree_as_full_sum,degree_as_full_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hi : incident e v
  · simp [hi,h e hi]
  · simp [hi]

def spokesSelected {r : ℕ} (S : Finset (Edge r)) : Finset (Vertex r) :=
  Finset.univ.filter fun i=>(Sum.inl i : Edge r)∈S

theorem hub_degree_eq_selected_spokes {r : ℕ} (S : Finset (Edge r)) :
    degree S none=((spokesSelected S).card : ℝ) := by
  classical
  rw [degree_as_full_sum,Fintype.sum_sum_type]
  have hh : (∑ i ∈ spokesSelected S,(1:ℝ))=((spokesSelected S).card:ℝ) := by simp
  have hg : (∑ i : Vertex r,if (Sum.inl i:Edge r)∈S then (1:ℝ) else 0)=
      ((spokesSelected S).card:ℝ) := by rw [← hh,spokesSelected,Finset.sum_filter]
  simpa [incident,source,target] using hg

private theorem sum_two {A : Type*} [Fintype A] [DecidableEq A] (u v : A)
    (hne : u≠v) (q : A→ℝ) :
    (∑ i,if i=u ∨ i=v then q i else 0)=q u+q v := by
  calc
    _ = ∑ i,((if i=u then q i else 0)+(if i=v then q i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hu : i=u
      · subst i; simp [hne]
      · by_cases hv : i=v
        · subst i; simp [hu]
        · simp [hu,hv]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem exact_rim_degree {r : ℕ} (hr : 1≤r) (S : Finset (Edge r)) (v : Vertex r) :
    degree S (some v)=(if (Sum.inl v:Edge r)∈S then 1 else 0)+
      (if (Sum.inr (pred v):Edge r)∈S then 1 else 0)+(if (Sum.inr v:Edge r)∈S then 1 else 0) := by
  classical
  rw [degree_as_full_sum,Fintype.sum_sum_type]
  have hz : (none : Node r)≠some v := by intro h; cases h
  have hn (j : Vertex r) : next j=v ↔ j=pred v := by
    constructor
    · intro h; rw [← h,pred_next]
    · intro h; rw [h,next_pred]
  simp only [incident,source,target,Option.some.injEq,hz,false_or,hn]
  have hs : (∑ i : Vertex r, if (Sum.inl i:Edge r)∈S then (if i=v then (1:ℝ) else 0) else 0)=
      if (Sum.inl v:Edge r)∈S then 1 else 0 := by
    calc
      _ = ∑ i : Vertex r,if i=v then (if (Sum.inl i:Edge r)∈S then (1:ℝ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=v <;> simp [h]
      _ = _ := by simp
  have ht : (∑ i : Vertex r,if (Sum.inr i:Edge r)∈S then (if i=v∨i=pred v then (1:ℝ) else 0) else 0) =
      (if (Sum.inr v:Edge r)∈S then 1 else 0)+(if (Sum.inr (pred v):Edge r)∈S then 1 else 0) := by
    calc
      _ = ∑ i : Vertex r,if i=v∨i=pred v then (if (Sum.inr i:Edge r)∈S then (1:ℝ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=v∨i=pred v <;> simp [h]
      _ = _ := sum_two v (pred v) (pred_ne hr v).symm _
  rw [hs,ht]
  ring

theorem actual_chosen_perfect {r : ℕ} (hr : 1≤r) (m : Matching r) :
    perfectSet (actualChosenEdges m) := by
  classical
  intro v
  calc
    _ = ∑ e : Edge r,if incident e v then edgeMass (pointLaw m) e else 0 := by
      rw [degree_as_full_sum]
      simp only [actualChosenEdges,Finset.mem_filter,Finset.mem_univ,true_and,point_actual_edge_mass]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h₁ : incident e v <;> by_cases h₂ : used m e=true <;> simp [h₁,h₂]
    _ = 1 := incidence_mass_one hr (pointLaw m) v

theorem exact_perfect_set_matching {r : ℕ} (hr : 1≤r) (S : Finset (Edge r))
    (hS : perfectSet S) : ∃! m : Matching r,actualChosenEdges m=S := by
  classical
  have hcard := hS none
  rw [hub_degree_eq_selected_spokes] at hcard
  have hc : (spokesSelected S).card=1 := by exact_mod_cast hcard
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hL (i : Vertex r) : (Sum.inl i:Edge r)∈S ↔ i=j := by
    have hl : i∈spokesSelected S ↔ (Sum.inl i:Edge r)∈S := by simp [spokesSelected]
    rw [← hl,hj,Finset.mem_singleton]
  let m : Matching r := {
    partner := j
    rim := fun i=>decide ((Sum.inr i:Edge r)∈S)
    cover := by
      intro i
      have hd := hS (some i)
      rw [exact_rim_degree hr S i] at hd
      have heq : i=j↔j=i := eq_comm
      simp only [hL i,heq] at hd
      change (if j=i then (1:ℤ) else 0)+bit (decide ((Sum.inr (pred i):Edge r)∈S))+
        bit (decide ((Sum.inr i:Edge r)∈S))=1
      by_cases h₁ : j=i <;> by_cases h₂ : (Sum.inr (pred i):Edge r)∈S <;>
        by_cases h₃ : (Sum.inr i:Edge r)∈S <;> norm_num [h₁,h₂,h₃,bit] at hd
      all_goals norm_num [h₁,h₂,h₃,bit] }
  refine ⟨m,?_,?_⟩
  · ext e
    cases e with
    | inl i =>
      simp only [actualChosenEdges,Finset.mem_filter,Finset.mem_univ,true_and,used,decide_eq_true_eq,hL]
      change j=i↔i=j
      exact eq_comm
    | inr i => simp [actualChosenEdges,used,m]
  · intro m' hm'
    have hm : (Sum.inl m'.partner : Edge r)∈actualChosenEdges m' := by simp [actualChosenEdges,used]
    rw [hm',hL] at hm
    exact (matchingEquiv r).injective hm

def matchingPerfectEquiv {r : ℕ} (hr : 1≤r) :
    Matching r ≃ {S : Finset (Edge r)//perfectSet S} :=
  Equiv.ofBijective (fun m=>⟨actualChosenEdges m,actual_chosen_perfect hr m⟩)
    ⟨by
      intro m n h
      have h' : actualChosenEdges m=actualChosenEdges n := congrArg Subtype.val h
      obtain ⟨w,_,hw⟩ := exact_perfect_set_matching hr (actualChosenEdges n) (actual_chosen_perfect hr n)
      exact (hw m h').trans (hw n rfl).symm,
     by
      intro ⟨S,hS⟩
      obtain ⟨m,hm,_⟩ := exact_perfect_set_matching hr S hS
      exact ⟨m,Subtype.ext hm⟩⟩

#print axioms degree_depends_only_on_incident
#print axioms exact_rim_degree
#print axioms exact_perfect_set_matching
#print axioms matchingPerfectEquiv
end
end MFS.OddWheelLabelled
