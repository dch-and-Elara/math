import OddWheelPhysicalCutLaws

/-! The physical parent of the literal three-node cut is exactly the
original odd-wheel matching with center spoke absent. True probability
weights, original edge marginals and entropy transport without loss. -/
namespace MFS.OddWheelLabelled
open MFS.OddWheelWorstRoot MFS.OddWheelWorstRoot.Coordinates MFS.OddWheelRooted
open Finset
open scoped BigOperators
noncomputable section

theorem point_cut_mass_card {r : ℕ} (m : Matching r) (U : Finset (Node r)) :
    crossingMass (pointLaw m) U=((restrictCrosses (actualChosenEdges m) U).card:ℝ) := by
  classical
  have hsum : (∑ e ∈ restrictCrosses (actualChosenEdges m) U,(1:ℝ))=
      ((restrictCrosses (actualChosenEdges m) U).card:ℝ) := by simp
  rw [← hsum]
  unfold crossingMass
  simp only [restrictCrosses,actualChosenEdges,Finset.sum_filter,point_actual_edge_mass]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h₁ : crossing U e <;> by_cases h₂ : used m e=true <;> simp [h₁,h₂]

private theorem no_internal_rim_if_partner {r : ℕ} (m : Matching r) (i : Vertex r)
    (h : m.partner=i) : m.rim (pred i)=false ∧ m.rim i=false := by
  have hc := m.cover i
  cases h₁ : m.rim (pred i) <;> cases h₂ : m.rim i <;> simp_all [bit]

theorem tight_matching_avoids_center {r : ℕ} (hr : 2≤r) (i : Vertex r)
    (P : CutParent (shore i)) (m : Matching r) (hE : actualChosenEdges m=P.edges) :
    m.partner≠i := by
  classical
  have hc := point_cut_mass_card m (shore i)
  rw [hE,P.exactly_one_cross,Finset.card_singleton] at hc
  have hd := incidence_counts_cut (by omega) (pointLaw m) (shore i)
  rw [(three_shore_size hr i).1,hc] at hd
  norm_num at hd
  intro h
  obtain ⟨h₁,h₂⟩ := no_internal_rim_if_partner m i h
  have hZ : innerMass (pointLaw m) (shore i)=0 := by
    unfold innerMass
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : innerEdge (shore i) e
    · rw [if_pos he]
      cases e with
      | inl j => exact False.elim (three_shore_inner_spoke i j he)
      | inr j =>
        rcases (three_shore_inner_rim hr i j).mp he with h|h
        · subst j; simp [point_actual_edge_mass,used,h₁]
        · subst j; simp [point_actual_edge_mass,used,h₂]
    · exact if_neg he
  linarith only [hd,hZ]

abbrev GoodMatching {r : ℕ} (i : Vertex r) := {m : Matching r // m.partner≠i}

def goodToPhysical {r : ℕ} (hr : 2≤r) (i : Vertex r) (m : GoodMatching i) : CutParent (shore i) :=
  Classical.choose (actual_zero_spoke_matching_in_tight_cut hr m.val i m.property)

theorem goodToPhysical_edges {r : ℕ} (hr : 2≤r) (i : Vertex r) (m : GoodMatching i) :
    (goodToPhysical hr i m).edges=actualChosenEdges m.val :=
  Classical.choose_spec (actual_zero_spoke_matching_in_tight_cut hr m.val i m.property)

def actualZeroSpokeEquiv {r : ℕ} (hr : 2≤r) (i : Vertex r) :
    GoodMatching i ≃ CutParent (shore i) :=
  Equiv.ofBijective (goodToPhysical hr i)
    ⟨by
      intro m n h
      apply Subtype.ext
      apply (matchingPerfectEquiv (show 1≤r by omega)).injective
      apply Subtype.ext
      change actualChosenEdges m.val=actualChosenEdges n.val
      rw [← goodToPhysical_edges hr i m,← goodToPhysical_edges hr i n,h],
    by
      intro P
      obtain ⟨m,hm,_⟩ := exact_perfect_set_matching (show 1≤r by omega) P.edges P.perfect
      let m' : GoodMatching i := ⟨m,tight_matching_avoids_center hr i P m hm⟩
      have he : (goodToPhysical hr i m').edges=P.edges := (goodToPhysical_edges hr i m').trans hm
      refine ⟨m',CutParent.eq_fields he ?_⟩
      have h := (goodToPhysical hr i m').exactly_one_cross
      rw [he,P.exactly_one_cross,Finset.singleton_inj] at h
      exact h.symm⟩

theorem physical_inverse_edges {r : ℕ} (hr : 2≤r) (i : Vertex r) (P : CutParent (shore i)) :
    P.edges=actualChosenEdges ((actualZeroSpokeEquiv hr i).symm P).val := by
  have h := goodToPhysical_edges hr i ((actualZeroSpokeEquiv hr i).symm P)
  change ((actualZeroSpokeEquiv hr i) ((actualZeroSpokeEquiv hr i).symm P)).edges=_ at h
  rwa [Equiv.apply_symm_apply] at h

theorem zero_spoke_forces_zero_weight {r : ℕ} (P : Law r) (i : Vertex r) (hZ : spoke P i=0)
    (m : Matching r) (h : m.partner=i) : P.weight m=0 := by
  have hm := (matchingEquiv r).symm_apply_apply m
  change canonical m.partner=m at hm
  rwa [spoke_weight,← h,hm] at hZ

theorem sum_physical_weights {r : ℕ} (hr : 2≤r) (i : Vertex r) (g : Matching r→ℝ)
    (hz : ∀ m,m.partner=i→g m=0) :
    (∑ C : CutParent (shore i),g ((actualZeroSpokeEquiv hr i).symm C).val)=∑ m,g m := by
  classical
  let p := fun m : Matching r=>m.partner≠i
  have hh : (∑ m : {m // ¬p m},g m.val)=0 := by
    apply Finset.sum_eq_zero
    intro m _
    exact hz m.val (not_not.mp m.property)
  have hs := Fintype.sum_subtype_add_sum_subtype p g
  rw [hh,add_zero] at hs
  exact ((actualZeroSpokeEquiv hr i).symm.sum_comp (fun m=>g m.val)).trans hs

def lawToPhysicalCut {r : ℕ} (hr : 2≤r) (i : Vertex r) (P : Law r) (hZ : spoke P i=0) :
    CutLaw (shore i) where
  w C := P.weight ((actualZeroSpokeEquiv hr i).symm C).val
  nonneg C := P.nonneg ((actualZeroSpokeEquiv hr i).symm C).val
  total := (sum_physical_weights hr i P.weight (zero_spoke_forces_zero_weight P i hZ)).trans P.total

theorem physical_cut_contains_parent_entropy {r : ℕ} (hr : 2≤r) (i : Vertex r) (P : Law r)
    (hZ : spoke P i=0) : physicalCutEntropy (lawToPhysicalCut hr i P hZ)=entropy P := by
  change (∑ C : CutParent (shore i),f (P.weight ((actualZeroSpokeEquiv hr i).symm C).val))=_
  exact sum_physical_weights hr i (fun m=>f (P.weight m))
    (fun m h=>by
      change f (P.weight m)=0
      rw [zero_spoke_forces_zero_weight P i hZ m h]
      simp [f])

theorem lawPhysicalCut_edge_readback {r : ℕ} (hr : 2≤r) (i : Vertex r) (P : Law r)
    (hZ : spoke P i=0) (e : Edge r) :
    (∑ C : CutParent (shore i),if e∈C.edges then (lawToPhysicalCut hr i P hZ).w C else 0)=edgeMass P e := by
  classical
  calc
    _ = (∑ C : CutParent (shore i),
      if e∈actualChosenEdges ((actualZeroSpokeEquiv hr i).symm C).val
      then P.weight ((actualZeroSpokeEquiv hr i).symm C).val else 0) := by
      apply Finset.sum_congr rfl
      intro C _
      rw [physical_inverse_edges hr i C]
      rfl
    _ = ∑ m : Matching r,if e∈actualChosenEdges m then P.weight m else 0 :=
      sum_physical_weights hr i (fun m=>if e∈actualChosenEdges m then P.weight m else 0)
        (fun m h=>by simp [zero_spoke_forces_zero_weight P i hZ m h])
    _ = _ := by rw [actual_selected_mass]; simp [actualChosenEdges]

#print axioms tight_matching_avoids_center
#print axioms actualZeroSpokeEquiv
#print axioms physical_cut_contains_parent_entropy
#print axioms lawPhysicalCut_edge_readback
end
end MFS.OddWheelLabelled
