import SS3.Finish

open Set Journal.Weights

namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G]

/-- The number of cosets of `K` contained entirely in `F`. -/
noncomputable def forbiddenCosetCount (K : AddSubgroup G) (F : Set G) : ℕ :=
  (QuotientAddGroup.mk' K '' core K F).ncard

private theorem quotient_sums_bound (M : Matroid E) (W : E → Set G) (hb : Bound M W) :
    1 + mass M (project (periodQuotient (sums M W)) W) ≤
      (periodQuotient (sums M W) '' sums M W).ncard + rank M := by
  let S := sums M W
  have h : Nat.card (periods S) * (1 + mass M (project (periodQuotient S) W)) ≤
      Nat.card (periods S) * ((periodQuotient S '' S).ncard + rank M) := by
    rw [Nat.mul_add _ ((periodQuotient S '' S).ncard) (rank M), ← ncard_eq_card_periods_mul S]
    exact hb
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

private theorem quotient_forbidden_count (S F : Set G) :
    (periodQuotient S '' S).ncard ≤ (S \ F).ncard + forbiddenCosetCount (periods S) F := by
  let q := periodQuotient S
  have hcover : q '' S ⊆ (q '' (S \ F)) ∪ (q '' core (periods S) F) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : q x ∈ q '' (S \ F)
    · exact Or.inl h
    · right
      refine ⟨x, ?_, rfl⟩
      intro k hk
      by_contra hkF
      have hkS := (mem_periods.mp hk x).mpr hx
      have heq : q (x + k) = q x :=
        ((QuotientAddGroup.mk'_eq_mk' (periods S)).mpr ⟨k, hk, rfl⟩).symm
      exact h ⟨x + k, ⟨hkS, hkF⟩, heq⟩
  calc
    _ ≤ ((q '' (S \ F)) ∪ (q '' core (periods S) F)).ncard := Set.ncard_le_ncard hcover
    _ ≤ (q '' (S \ F)).ncard + (q '' core (periods S) F).ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_right Set.ncard_image_le _

/-- At the actual period subgroup, each coset of attainable sums contributes
an allowed sum unless the entire coset is forbidden. -/
theorem forbidden_sums_bound (M : Matroid E) (W : E → Set G) (hb : Bound M W) (F : Set G) :
    1 + mass M (project (periodQuotient (sums M W)) W) ≤
      (sums M W \ F).ncard + (rank M + forbiddenCosetCount (periods (sums M W)) F) := by
  have h := Nat.add_le_add_right (quotient_forbidden_count (sums M W) F) (rank M)
  exact (quotient_sums_bound M W hb).trans (by omega)

/-- A lower bound verified in every quotient also bounds the number of allowed sums. -/
theorem forbidden_sums_ncard_of_forall (M : Matroid E) (W : E → Set G) (hb : Bound M W)
    (F : Set G) (n : ℕ) (h : ∀ K : AddSubgroup G,
      n ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W) - (rank M + forbiddenCosetCount K F)) :
    n ≤ (sums M W \ F).ncard :=
  (h (periods (sums M W))).trans (Nat.sub_le_iff_le_add.mpr (forbidden_sums_bound M W hb F))

private theorem sums_eq_univ_of_period_mass (M : Matroid E) (W : E → Set G) (hb : Bound M W)
    (h : Nat.card (G ⧸ periods (sums M W)) + rank M ≤
      1 + mass M (project (periodQuotient (sums M W)) W)) : sums M W = univ := by
  have hcard := Nat.le_of_add_le_add_right (h.trans (quotient_sums_bound M W hb))
  have himage : periodQuotient (sums M W) '' sums M W = univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simpa only [Set.ncard_univ] using hcard)
  refine Set.eq_univ_of_forall fun x => mem_image_periodQuotient.mp ?_
  rw [himage]
  exact Set.mem_univ _

/-- The quotient rank threshold for every subgroup suffices to attain every target. -/
theorem sums_eq_univ_of_forall (M : Matroid E) (W : E → Set G) (hb : Bound M W)
    (h : ∀ K : AddSubgroup G,
      Nat.card (G ⧸ K) + rank M ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    sums M W = univ :=
  sums_eq_univ_of_period_mass M W hb (h (periods (sums M W)))

/-- For a nonempty sumset, only proper subgroups need to meet the rank threshold. -/
theorem sums_eq_univ_of_forall_proper (M : Matroid E) (W : E → Set G) (hb : Bound M W)
    (hne : (sums M W).Nonempty) (h : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    sums M W = univ := by
  by_cases htop : periods (sums M W) = ⊤
  · obtain ⟨s, hs⟩ := hne
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : x - s ∈ periods (sums M W) := by rw [htop]; exact AddSubgroup.mem_top _
    simpa only [add_comm s (x - s), sub_add_cancel] using (mem_periods.mp hx s).mpr hs
  · exact sums_eq_univ_of_period_mass M W hb (h (periods (sums M W)) htop)

variable [Finite E]

theorem forbidden_sums_bound_rank_le_three (M : Matroid E) (W : E → Set G) (hr : rank M ≤ 3)
    (F : Set G) : 1 + mass M (project (periodQuotient (sums M W)) W) ≤
      (sums M W \ F).ncard + (rank M + forbiddenCosetCount (periods (sums M W)) F) :=
  forbidden_sums_bound M W (schrijverSeymour_rank_le_three M W hr) F

theorem forbidden_sums_ncard_rank_le_three_of_forall (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) (F : Set G) (n : ℕ) (h : ∀ K : AddSubgroup G,
      n ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W) - (rank M + forbiddenCosetCount K F)) :
    n ≤ (sums M W \ F).ncard :=
  forbidden_sums_ncard_of_forall M W (schrijverSeymour_rank_le_three M W hr) F n h

theorem sums_eq_univ_rank_le_three_of_forall (M : Matroid E) (W : E → Set G) (hr : rank M ≤ 3)
    (h : ∀ K : AddSubgroup G,
      Nat.card (G ⧸ K) + rank M ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    sums M W = univ :=
  sums_eq_univ_of_forall M W (schrijverSeymour_rank_le_three M W hr) h

theorem sums_eq_univ_rank_le_three_of_forall_proper (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) (hne : (sums M W).Nonempty) (h : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    sums M W = univ :=
  sums_eq_univ_of_forall_proper M W (schrijverSeymour_rank_le_three M W hr) hne h

end SS3
