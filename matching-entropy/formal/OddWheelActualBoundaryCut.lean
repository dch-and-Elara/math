import OddWheelActualK4

/-! C339 L32 second half, with the literal three-consecutive-rim shore
in the same actual odd-wheel matching model as the independently sealed L16. -/
namespace MFS.OddWheelRooted
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates
open Finset
open scoped BigOperators
noncomputable section

theorem next_pred {r : ℕ} (i : Vertex r) : next (pred i)=i := by
  have hi := i.isLt
  apply Fin.ext
  unfold pred next
  dsimp
  split <;> split <;> omega

theorem pred_next {r : ℕ} (i : Vertex r) : pred (next i)=i := by
  have hi := i.isLt
  apply Fin.ext
  unfold pred next
  dsimp
  split <;> split <;> omega

theorem next_ne {r : ℕ} (hr : 1≤r) (i : Vertex r) : next i≠i := by
  intro h
  have hv := congrArg Fin.val h
  change (if i.val=2*r then 0 else i.val+1)=i.val at hv
  split at hv <;> omega

theorem pred_ne {r : ℕ} (hr : 1≤r) (i : Vertex r) : pred i≠i := by
  intro h
  have hv := congrArg Fin.val h
  change (if i.val=0 then 2*r else i.val-1)=i.val at hv
  split at hv <;> omega

theorem pred_ne_next {r : ℕ} (hr : 2≤r) (i : Vertex r) : pred i≠next i := by
  intro h
  have hi := i.isLt
  have hv := congrArg Fin.val h
  change (if i.val=0 then 2*r else i.val-1)=(if i.val=2*r then 0 else i.val+1) at hv
  split at hv <;> split at hv <;> omega

theorem next_next_avoids_three {r : ℕ} (hr : 2≤r) (i : Vertex r) :
    next (next i)≠pred i ∧ next (next i)≠i ∧ next (next i)≠next i := by
  refine ⟨?_,?_,next_ne (by omega) _⟩
  · intro h
    have hi := i.isLt
    have hv := congrArg Fin.val h
    unfold next pred at hv
    dsimp at hv
    split at hv <;> split at hv <;> split at hv <;> omega
  · intro h
    have hi := i.isLt
    have hv := congrArg Fin.val h
    unfold next at hv
    dsimp at hv
    split at hv <;> split at hv <;> omega

def shore {r : ℕ} (i : Vertex r) : Finset (Node r) :=
  {some (pred i),some i,some (next i)}

theorem hub_not_mem_shore {r : ℕ} (i : Vertex r) : none∉shore i := by simp [shore]
theorem rim_mem_shore {r : ℕ} (i j : Vertex r) :
    some j∈shore i ↔ j=pred i ∨ j=i ∨ j=next i := by simp [shore]

def innerEdge {r : ℕ} (U : Finset (Node r)) (e : Edge r) : Prop :=
  source e∈U ∧ target e∈U
def crossing {r : ℕ} (U : Finset (Node r)) (e : Edge r) : Prop :=
  (source e∈U ∧ target e∉U) ∨ (source e∉U ∧ target e∈U)
def innerMass {r : ℕ} (P : Law r) (U : Finset (Node r)) : ℝ := by
  classical
  exact ∑ e,if innerEdge U e then edgeMass P e else 0
def crossingMass {r : ℕ} (P : Law r) (U : Finset (Node r)) : ℝ := by
  classical
  exact ∑ e,if crossing U e then edgeMass P e else 0

theorem three_shore_inner_rim {r : ℕ} (hr : 2≤r) (i j : Vertex r) :
    innerEdge (shore i) (.inr j) ↔ j=pred i ∨ j=i := by
  change (some j∈shore i ∧ some (next j)∈shore i) ↔ _
  simp only [rim_mem_shore]
  constructor
  · rintro ⟨hj,hk⟩
    rcases hj with hj|hj|hj
    · exact Or.inl hj
    · exact Or.inr hj
    · subst j
      obtain ⟨ha,hb,hc⟩ := next_next_avoids_three hr i
      exact False.elim (hk.elim ha (fun h=>h.elim hb hc))
  · rintro (rfl|rfl)
    · rw [next_pred]
      exact ⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩

theorem three_shore_inner_spoke {r : ℕ} (i j : Vertex r) :
    ¬innerEdge (shore i) (.inl j) := by
  exact fun h=>hub_not_mem_shore i h.1

private theorem sum_two_distinct {A : Type} [Fintype A] [DecidableEq A] (x y : A)
    (hne : x≠y) (q : A→ℝ) :
    (∑ i,if i=x ∨ i=y then q i else 0)=q x+q y := by
  calc
    _ = ∑ i, ((if i=x then q i else 0)+(if i=y then q i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hx : i=x
      · subst i
        simp [hne]
      · by_cases hy : i=y
        · subst i
          simp [hx]
        · simp [hx,hy]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

local instance {r : ℕ} (e : Edge r) (v : Node r) : Decidable (incident e v) :=
  Classical.propDecidable _

theorem incidence_mass_one {r : ℕ} (hr : 1≤r) (P : Law r) (v : Node r) :
    (∑ e, if incident e v then edgeMass P e else 0)=1 := by
  classical
  rw [Fintype.sum_sum_type]
  cases v with
  | none =>
    simp [incident,source,target,edgeMass,spoke_sum]
  | some j =>
    have hn (i : Vertex r) : next i=j ↔ i=pred j := by
      constructor
      · intro h
        rw [← h,pred_next]
      · intro h
        rw [h,next_pred]
    have hz : (none : Node r)≠some j := by intro h; cases h
    simp only [incident,source,target,edgeMass,hz,Option.some.injEq,false_or,hn,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [sum_two_distinct j (pred j) (pred_ne hr j).symm]
    linarith only [spoke_from_rim P j]

private theorem different_endpoints {r : ℕ} (hr : 1≤r) (e : Edge r) : source e≠target e := by
  cases e with
  | inl i => intro h; cases h
  | inr i => exact fun h=>next_ne hr i (Option.some.inj h).symm

theorem incidence_counts_cut {r : ℕ} (hr : 1≤r) (P : Law r) (U : Finset (Node r)) :
    (U.card : ℝ)=2*innerMass P U+crossingMass P U := by
  classical
  have ht : (∑ v ∈ U, ∑ e : Edge r, if incident e v then edgeMass P e else 0)=(U.card : ℝ) := by
    simp only [incidence_mass_one hr P,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.sum_comm] at ht
  rw [← ht,innerMass,crossingMass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let w := edgeMass P e
  have he : (∑ v ∈ U,if incident e v then w else 0) =
      (if source e∈U then w else 0)+(if target e∈U then w else 0) := by
    calc
      _ = ∑ v ∈ U,((if v=source e then w else 0)+(if v=target e then w else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h₁ : v=source e
        · subst v
          simp [incident,different_endpoints hr e]
        · by_cases h₂ : v=target e
          · subst v
            simp [incident,h₁]
          · have hg : ¬incident e v := fun h=>h.elim (fun hh=>h₁ hh.symm) (fun hh=>h₂ hh.symm)
            simp only [if_neg hg,if_neg h₁,if_neg h₂,zero_add]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [he]
  by_cases h₁ : source e∈U <;> by_cases h₂ : target e∈U <;>
    simp [innerEdge,crossing,h₁,h₂,w]
  ring

theorem zero_spoke_forces_one_internal {r : ℕ} (P : Law r) (i : Vertex r)
    (hi : spoke P i=0) (m : Matching r) (hm : 0<P.weight m) :
    (m.rim (pred i)=true ∧ m.rim i=false) ∨ (m.rim (pred i)=false ∧ m.rim i=true) := by
  have hn : m.partner≠i := by
    intro h
    have h' := (matchingEquiv r).symm_apply_apply m
    change canonical m.partner=m at h'
    rw [h] at h'
    rw [spoke_weight,h'] at hi
    exact hm.ne' hi
  have hc := m.cover i
  cases h₁ : m.rim (pred i) <;> cases h₂ : m.rim i <;> simp_all [bit]

theorem three_shore_inner_mass {r : ℕ} (hr : 2≤r) (P : Law r) (i : Vertex r)
    (hi : spoke P i=0) : innerMass P (shore i)=1 := by
  classical
  unfold innerMass
  rw [Fintype.sum_sum_type]
  simp only [three_shore_inner_spoke,three_shore_inner_rim hr,if_false,Finset.sum_const_zero,
    zero_add,edgeMass]
  rw [sum_two_distinct (pred i) i (pred_ne (by omega) i)]
  linarith only [spoke_from_rim P i,hi]

theorem three_shore_size {r : ℕ} (hr : 2≤r) (i : Vertex r) :
    (shore i).card=3 ∧ (Finset.univ \ shore i).card=2*r-1 ∧
      3≤(Finset.univ \ shore i).card ∧ Odd ((Finset.univ \ shore i).card) := by
  have h₁ : some (pred i) ∉ ({some i,some (next i)} : Finset (Node r)) := by
    simp [pred_ne (show 1≤r by omega) i,pred_ne_next hr i]
  have h₂ : some i ∉ ({some (next i)} : Finset (Node r)) := by
    simp [(next_ne (show 1≤r by omega) i).symm]
  have hU : (shore i).card=3 := by
    rw [shore,Finset.card_insert_of_notMem h₁,Finset.card_insert_of_notMem h₂]
    simp
  have hC : (Finset.univ \ shore i).card=2*r-1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hU]
    simp only [Finset.card_univ,Fintype.card_option,Fintype.card_fin]
    omega
  refine ⟨hU,hC,by omega,⟨r-1,?_⟩⟩
  rw [hC]
  omega

theorem original_L32_boundary {r : ℕ} (hr : 2≤r) (P : Law r) (i : Vertex r)
    (hi : spoke P i=0) :
    (∀ j,¬innerEdge (shore i) (.inl j)) ∧
    (∀ j,innerEdge (shore i) (.inr j) ↔ j=pred i ∨ j=i) ∧
    (∀ m : Matching r,0<P.weight m →
      (m.rim (pred i)=true ∧ m.rim i=false) ∨ (m.rim (pred i)=false ∧ m.rim i=true)) ∧
    innerMass P (shore i)=1 ∧ crossingMass P (shore i)=1 ∧
    (shore i).card=3 ∧ (Finset.univ \ shore i).card=2*r-1 ∧
    3≤(Finset.univ \ shore i).card ∧ Odd ((Finset.univ \ shore i).card) := by
  have hi' := three_shore_inner_mass hr P i hi
  obtain ⟨hc,hco,hge,hod⟩ := three_shore_size hr i
  have h := incidence_counts_cut (by omega) P (shore i)
  rw [hc, hi'] at h
  norm_num at h
  exact ⟨three_shore_inner_spoke i,three_shore_inner_rim hr i,
    zero_spoke_forces_one_internal P i hi,hi',by linarith only [h],hc,hco,hge,hod⟩

#print axioms three_shore_inner_rim
#print axioms incidence_counts_cut
#print axioms zero_spoke_forces_one_internal
#print axioms original_L32_boundary
end
end MFS.OddWheelRooted
