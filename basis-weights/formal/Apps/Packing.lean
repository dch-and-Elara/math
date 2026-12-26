import Apps.Resilience

open Set

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- `U` is the set of element-label pairs used by a basis realization of `s`. -/
def RealizesPairs (M : Matroid E) (W : E → Set G) (s : G) (U : Set (E × G)) : Prop :=
  ∃ (B : Finset E) (f : E → G), M.IsBase (B : Set E) ∧
    (∀ e ∈ B, f e ∈ W e) ∧ (∑ e ∈ B, f e) = s ∧
    U = (fun e => (e, f e)) '' (B : Set E)

private theorem realizesPairs_mono {M : Matroid E} {V W : E → Set G}
    (hsub : ∀ e, V e ⊆ W e) {s : G} {U : Set (E × G)} (h : RealizesPairs M V s U) :
    RealizesPairs M W s U := by
  obtain ⟨B, f, hB, hf, hs, hU⟩ := h
  exact ⟨B, f, hB, fun e he => hsub e (hf e he), hs, hU⟩

private theorem labels_mem_of_forall₂ {M : Matroid E} {W : E → Set G}
    {targets : List G} {pairs : List (Set (E × G))}
    (h : List.Forall₂ (RealizesPairs M W) targets pairs)
    {U : Set (E × G)} (hU : U ∈ pairs) {p : E × G} (hp : p ∈ U) : p.2 ∈ W p.1 := by
  induction h with
  | nil => cases hU
  | cons hfirst _ ih =>
    rcases List.mem_cons.mp hU with rfl | hU
    · obtain ⟨B, f, _, hf, _, rfl⟩ := hfirst
      obtain ⟨e, he, rfl⟩ := hp
      exact hf e he
    · exact ih hU

variable [Finite E] [Finite G]

private theorem mem_sums_of_packing_margin (M : Matroid E) (W : E → Set G) (hr : rank M ≤ 3)
    (k : ℕ) (hlen : ∀ e, k < (W e).ncard)
    (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + k * rank M ≤
        1 + mass M (project (QuotientAddGroup.mk' K) W)) (s : G) : s ∈ sums M W := by
  have hv : Valid W := fun e =>
    (Set.ncard_pos (Set.toFinite (W e))).mp ((Nat.zero_le k).trans_lt (hlen e))
  have hfull := sums_eq_univ_rank_le_three_of_forall_proper M W hr (sums_nonempty M W hv)
    (fun K hK => (Nat.le_add_right _ _).trans (hmargin K hK))
  rw [hfull]
  exact Set.mem_univ s

/-- A list of `k + 1` prescribed sums admits pairwise disjoint realizations in
element-label pairs. Targets may repeat, and bases may share elements. -/
theorem pack_target_sums_rank_le_three (M : Matroid E) (W : E → Set G) (hr : rank M ≤ 3)
    (k : ℕ) (hlen : ∀ e, k < (W e).ncard)
    (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + k * rank M ≤
        1 + mass M (project (QuotientAddGroup.mk' K) W))
    (targets : List G) (htargets : targets.length = k + 1) :
    ∃ pairs : List (Set (E × G)),
      List.Forall₂ (RealizesPairs M W) targets pairs ∧ pairs.Pairwise Disjoint := by
  classical
  induction k generalizing W targets with
  | zero =>
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp htargets
    obtain ⟨B, hB, f, hf, hs⟩ := mem_sums_of_packing_margin M W hr 0 hlen hmargin s
    refine ⟨[(fun e => (e, f e)) '' (B : Set E)], ?_, List.pairwise_singleton _ _⟩
    exact List.Forall₂.cons ⟨B, f, hB, hf, hs, rfl⟩ List.Forall₂.nil
  | succ k ih =>
    cases targets with
    | nil => simp at htargets
    | cons s rest =>
      have hrest : rest.length = k + 1 := Nat.succ.inj htargets
      obtain ⟨B, hB, f, hf, hs⟩ := mem_sums_of_packing_margin M W hr (k + 1) hlen hmargin s
      let U := (fun e => (e, f e)) '' (B : Set E)
      let V (e : E) := if e ∈ B then W e \ {f e} else W e
      have hsub (e : E) : V e ⊆ W e := by
        by_cases he : e ∈ B <;> simp [V, he, Set.sdiff_subset]
      have hremoved (e : E) : (W e \ V e).ncard = mark (B : Set E) e := by
        by_cases he : e ∈ B
        · have he' : e ∈ (B : Set E) := he
          simp only [V, ite_eq_left he, Set.sdiff_sdiff_right_self,
            Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (hf e he)),
            Set.ncard_singleton, mark, ite_eq_left he']
        · have he' : e ∉ (B : Set E) := he
          simp only [V, ite_eq_right he, Set.sdiff_self, Set.ncard_empty, mark, ite_eq_right he']
      have hbudget : (∑ᶠ e, (W e \ V e).ncard) = rank M := calc
        _ = total (mark (B : Set E)) := finsum_congr hremoved
        _ = B.card := (total_mark (B : Set E)).trans (Set.ncard_coe_finset B)
        _ = rank M := by
          rw [← Set.ncard_coe_finset B]
          exact congrArg ENat.toNat hB.encard_eq_eRank
      have hlenV (e : E) : k < (V e).ncard := by
        have hsplit := Set.ncard_sdiff_add_ncard_of_subset (hsub e)
        have hdeletion : (W e \ V e).ncard ≤ 1 := by
          rw [hremoved, mark]
          split <;> omega
        have := hlen e
        omega
      have hmarginV (K : AddSubgroup G) (hK : K ≠ ⊤) :
          Nat.card (G ⧸ K) + rank M + k * rank M ≤
            1 + mass M (project (QuotientAddGroup.mk' K) V) := by
        have hloss := mass_removal_bound M W V (QuotientAddGroup.mk' K) hsub
        rw [hbudget] at hloss
        have hm := hmargin K hK
        rw [Nat.succ_mul] at hm
        omega
      obtain ⟨pairs, hreal, hpair⟩ := ih V hlenV hmarginV rest hrest
      have hhead : ∀ T ∈ pairs, Disjoint U T := by
        intro T hT
        refine Set.disjoint_left.mpr fun p hpU hpT => ?_
        obtain ⟨e, he, rfl⟩ := hpU
        have he' : e ∈ B := he
        have hmem : f e ∈ V e := labels_mem_of_forall₂ hreal hT hpT
        simp [V, he'] at hmem
      refine ⟨U :: pairs, ?_, List.pairwise_cons.mpr ⟨hhead, hpair⟩⟩
      exact List.Forall₂.cons ⟨B, f, hB, hf, hs, rfl⟩
        (List.Forall₂.imp (fun _ _ h => realizesPairs_mono hsub h) hreal)

end SS3
