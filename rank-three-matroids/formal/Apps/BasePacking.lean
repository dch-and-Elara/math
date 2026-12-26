import Apps.Resilience

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G] [Finite G]

private theorem exists_base_for_target_avoiding (M : Matroid E) (w : E → G) (hr : rank M ≤ 3)
    (b : ℕ) (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + b ≤
        1 + mass M (project (QuotientAddGroup.mk' K) (fun e => {w e})))
    (D : Set E) (hD : D.ncard ≤ b)
    (hex : ∃ B : Finset E, M.IsBase (B : Set E) ∧ Disjoint (B : Set E) D) (s : G) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ (∑ e ∈ B, w e) = s ∧ Disjoint (B : Set E) D := by
  classical
  let W (e : E) : Set G := {w e}
  let V (e : E) : Set G := if e ∈ D then ∅ else W e
  have hsub (e : E) : V e ⊆ W e := by
    by_cases he : e ∈ D <;> simp [V, he]
  have hcount : (∑ᶠ e, (W e \ V e).ncard) = D.ncard := calc
    _ = total (mark D) := finsum_congr fun e => by
      by_cases he : e ∈ D <;> simp [W, V, mark, he]
    _ = _ := total_mark D
  have hne : (sums M V).Nonempty := by
    obtain ⟨B, hB, hdisj⟩ := hex
    refine ⟨∑ e ∈ B, w e, B, hB, w, ?_, rfl⟩
    intro e he
    have heD : e ∉ D := fun heD => Set.disjoint_left.mp hdisj he heD
    simp [V, W, heD]
  have hfull := sums_eq_univ_of_removal_rank_le_three M W V hr b hsub
    (hcount.le.trans hD) hne hmargin
  have hs : s ∈ sums M V := hfull.symm ▸ Set.mem_univ s
  obtain ⟨B, hB, f, hf, hsum⟩ := hs
  have hf' (e : E) (he : e ∈ B) : w e = f e :=
    (Set.mem_singleton_iff.mp (hsub e (hf e he))).symm
  refine ⟨B, hB, (Finset.sum_congr rfl hf').trans hsum, Set.disjoint_left.mpr ?_⟩
  intro e he heD
  have h := hf e he
  simp [V, heD] at h

/-- The budget reserves one basis size for each deletion before the last target. -/
private theorem pack_bases_with_budget (M : Matroid E) (w : E → G) (hr : rank M ≤ 3)
    (b : ℕ) (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + b ≤
        1 + mass M (project (QuotientAddGroup.mk' K) (fun e => {w e})))
    (havoid : ∀ D : Set E, D.ncard ≤ b →
      ∃ B : Finset E, M.IsBase (B : Set E) ∧ Disjoint (B : Set E) D)
    (targets : List G) (D : Set E)
    (hbudget : targets ≠ [] → D.ncard + (targets.length - 1) * rank M ≤ b) :
    ∃ bases : List (Finset E),
      List.Forall₂ (fun s (B : Finset E) => M.IsBase (B : Set E) ∧ (∑ e ∈ B, w e) = s)
        targets bases ∧
      bases.Pairwise (fun (B C : Finset E) => Disjoint (B : Set E) (C : Set E)) ∧
      ∀ B ∈ bases, Disjoint (B : Set E) D := by
  induction targets generalizing D with
  | nil => exact ⟨[], List.Forall₂.nil, List.Pairwise.nil, by simp⟩
  | cons s rest ih =>
    have hb : D.ncard + rest.length * rank M ≤ b := by
      simpa using hbudget (List.cons_ne_nil s rest)
    have hD : D.ncard ≤ b := (Nat.le_add_right _ _).trans hb
    obtain ⟨B, hB, hsum, hdisj⟩ :=
      exists_base_for_target_avoiding M w hr b hmargin D hD (havoid D hD) s
    have hnext : rest ≠ [] → (D ∪ (B : Set E)).ncard + (rest.length - 1) * rank M ≤ b := by
      intro hn
      have hcard : (B : Set E).ncard = rank M := congrArg ENat.toNat hB.encard_eq_eRank
      have hunion := Set.ncard_union_le D (B : Set E)
      rw [hcard] at hunion
      have hlen : rest.length - 1 + 1 = rest.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hn)
      have hmul : (rest.length - 1) * rank M + rank M = rest.length * rank M := by
        rw [← Nat.succ_mul]
        exact congrArg (· * rank M) hlen
      omega
    obtain ⟨bases, hreal, hpair, hrest⟩ := ih (D ∪ (B : Set E)) hnext
    refine ⟨B :: bases, List.Forall₂.cons ⟨hB, hsum⟩ hreal,
      List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
    · intro C hC
      exact ((hrest C hC).mono_right Set.subset_union_right).symm
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hdisj
      · exact (hrest C hC).mono_right Set.subset_union_left

/-- A margin of `k * rank M` and a basis avoiding every set within that budget
give element-disjoint bases for `k + 1` prescribed single-weight targets. -/
theorem pack_target_bases_rank_le_three (M : Matroid E) (w : E → G) (hr : rank M ≤ 3)
    (k : ℕ) (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + k * rank M ≤
        1 + mass M (project (QuotientAddGroup.mk' K) (fun e => {w e})))
    (havoid : ∀ D : Set E, D.ncard ≤ k * rank M →
      ∃ B : Finset E, M.IsBase (B : Set E) ∧ Disjoint (B : Set E) D)
    (targets : List G) (htargets : targets.length = k + 1) :
    ∃ bases : List (Finset E),
      List.Forall₂ (fun s (B : Finset E) => M.IsBase (B : Set E) ∧ (∑ e ∈ B, w e) = s)
        targets bases ∧
      bases.Pairwise (fun (B C : Finset E) => Disjoint (B : Set E) (C : Set E)) := by
  obtain ⟨bases, hreal, hpair, _⟩ :=
    pack_bases_with_budget M w hr (k * rank M) hmargin havoid targets ∅ (by simp [htargets])
  exact ⟨bases, hreal, hpair⟩

end SS3
