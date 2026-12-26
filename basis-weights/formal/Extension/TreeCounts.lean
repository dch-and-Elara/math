import Extension.Survival
import Extension.Graphic

/-! A maximal-coset cut test for edge-disjoint trees and multiplicities.
    Edges have indices, so parallel edges remain distinguishable. -/
open Set
namespace SS3

variable {E V G : Type*} [AddCommGroup G] {a b : E → V} {W : E → Set G} {k : ℕ}

def CutMargin (a b : E → V) (W : E → Set G) (k : ℕ) : Prop :=
  ∀ L : AddSubgroup G, IsCoatom L → ∀ (g : G ⧸ L) (U : Set V),
    U.Nonempty → Uᶜ.Nonempty → k <
      {e | ((a e ∈ U ∧ b e ∉ U) ∨ (b e ∈ U ∧ a e ∉ U)) ∧
           ∃ x ∈ W e, QuotientAddGroup.mk' L x ≠ g}.ncard

def TreeHit (a b : E → V) (W : E → Set G) (s : G) (B : Finset E) : Prop :=
  (B.card = Nat.card V - 1 ∧ IncidenceConnected a b (B : Set E)) ∧
    ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = s

variable [Finite E] [Finite V] [Nonempty V]

theorem treeHit_eq (hc : IncidenceConnected a b univ) (W : E → Set G) :
    TreeHit a b W = Hits (graphicMatroid a b) W := by
  funext s B
  rw [TreeHit,Hits,graphicMatroid_isBase_iff_spanningTree a b _ hc,ncard_coe_finset]

theorem connected_graphic_rank (hc : IncidenceConnected a b univ) :
    rank (graphicMatroid a b) = Nat.card V - 1 := by
  rw [rank, ← Matroid.eRk_univ_eq, ← rk,graphicMatroid_rk_eq_incidenceMatrix_rank]
  exact (incidenceMatrix_rank_eq_card_sub_one_iff ℚ a b univ).mpr hc

theorem CutMargin.deletion (hm : CutMargin a b W k) (hc : IncidenceConnected a b univ) :
    CoatomDeletionFullRank (graphicMatroid a b) W k := by
  intro L hL g Z hZ
  rw [connected_graphic_rank hc, graphicMatroid_rk_eq_incidenceMatrix_rank,
    incidenceMatrix_rank_eq_card_sub_one_iff,incidenceConnected_iff_cuts]
  intro U hU hUc
  have he := hm L hL g U hU hUc
  let X := {e | ((a e ∈ U ∧ b e ∉ U) ∨ (b e ∈ U ∧ a e ∉ U)) ∧
           ∃ x ∈ W e, QuotientAddGroup.mk' L x ≠ g}
  have hn : ¬ X ⊆ Z := fun hs => (not_lt_of_ge ((ncard_le_ncard hs).trans hZ)) he
  obtain ⟨e,⟨hcut,hx⟩,hz⟩ := Set.not_subset.mp hn
  exact ⟨e,⟨hz,hx⟩,hcut⟩

variable [Finite G] [Nontrivial G]

theorem CutMargin.robust (hm : CutMargin a b W k) (hc : IncidenceConnected a b univ)
    (hv : Valid W) (hn : Nat.card G ≤ Nat.card V) : Robust (graphicMatroid a b) W k :=
  (graphicMatroid_linearModel a b).robust_of_coatom_deletion_full_rank hv
    (by rw [connected_graphic_rank hc]; omega) (hm.deletion hc)

theorem CutMargin.count (hm : CutMargin a b W k) (hc : IncidenceConnected a b univ)
    (hv : Valid W) (hn : Nat.card G ≤ Nat.card V) (s : G) :
    let n := {B : Finset E | TreeHit a b W s B}.ncard
    k + 1 ≤ n ∧
      (Nat.card E).choose k ≤ n * (Nat.card E - (Nat.card V - 1)).choose k := by
  have hr := hm.robust hc hv hn
  have hg : 1 < Nat.card G := Finite.one_lt_card
  rw [treeHit_eq hc]
  refine ⟨hr.succ_le_ncard_hits (by rw [connected_graphic_rank hc]; omega) s,?_⟩
  have hd := hr.choose_le_ncard_hits_mul s
  rw [connected_graphic_rank hc,graphicMatroid_ground,Set.ncard_univ] at hd
  exact hd

theorem CutMargin.pack (hm : CutMargin a b W k) (hc : IncidenceConnected a b univ)
    (hv : Valid W) (hn : Nat.card G ≤ Nat.card V) (targets : List G)
    (hs : (targets.length - 1) * (Nat.card V - 1) ≤ k) :
    ∃ trees : List (Finset E), List.Forall₂ (TreeHit a b W) targets trees ∧
      trees.Pairwise (fun (B C : Finset E) => Disjoint (B : Set E) (C : Set E)) := by
  rw [treeHit_eq hc]
  exact (hm.robust hc hv hn).pack_hits targets (by rw [connected_graphic_rank hc]; exact hs)

end SS3
