import Apps.Forbidden

namespace SS3

variable {E G Q : Type*} [Finite E]

private theorem rk_le_add_ncard_sdiff (M : Matroid E) {A B : Set E} (h : B ⊆ A) :
    rk M A ≤ rk M B + (A \ B).ncard := by
  have hr := (M.eRk_le_eRk_add_eRk_sdiff h).trans
    (add_le_add_right (M.eRk_le_encard (A \ B)) (M.eRk B))
  have hB := (M.isRkFinite_set B).eRk_lt_top.ne
  have hdiff := Set.encard_ne_top_iff.mpr (Set.toFinite (A \ B))
  calc
    rk M A ≤ (M.eRk B + (A \ B).encard).toNat := ENat.toNat_le_toNat hr (by simp [hB, hdiff])
    _ = rk M B + (A \ B).ncard := ENat.toNat_add hB hdiff

/-- Count pairs consisting of an element and a weight present in just the first list. -/
private theorem total_ncard_fibre_sdiff [Finite Q] (A B : E → Set Q) :
    total (fun y => (fibre A y \ fibre B y).ncard) = total (fun e => (A e \ B e).ncard) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite Q
  calc
    _ = ∑ᶠ y : Q, ∑ᶠ e : E, mark (fibre A y \ fibre B y) e :=
      finsum_congr fun y => (total_mark (fibre A y \ fibre B y)).symm
    _ = ∑ᶠ y : Q, ∑ᶠ e : E, mark (A e \ B e) y :=
      finsum_congr fun _ => finsum_congr fun _ => rfl
    _ = ∑ᶠ e : E, ∑ᶠ y : Q, mark (A e \ B e) y := by
      simp only [finsum_eq_sum_of_fintype]
      exact Finset.sum_comm
    _ = _ := finsum_congr fun e => total_mark (A e \ B e)

variable [AddCommGroup G] [Finite G]

/-- Each removed label costs at most one unit of projected rank mass, even if
several original labels have the same image under `q`. -/
theorem mass_removal_bound [AddCommGroup Q] [Finite Q] (M : Matroid E) (W V : E → Set G)
    (q : G →+ Q) (hsub : ∀ e, V e ⊆ W e) :
    mass M (project q W) ≤ mass M (project q V) + ∑ᶠ e, (W e \ V e).ncard := by
  let A := project q W
  let B := project q V
  have hfibre (y : Q) : fibre B y ⊆ fibre A y :=
    fun e he => Set.image_mono (f := q) (hsub e) he
  have hrank := total_mono (fun y => rk_le_add_ncard_sdiff M (hfibre y))
  rw [total_plus] at hrank
  have hcount : total (fun y => (fibre A y \ fibre B y).ncard) ≤
      total (fun e => (W e \ V e).ncard) := by
    rw [total_ncard_fibre_sdiff]
    apply total_mono
    intro e
    exact (Set.ncard_le_ncard (Set.subset_image_sdiff q (W e) (V e))).trans Set.ncard_image_le
  exact hrank.trans (Nat.add_le_add_left hcount _)

/-- A margin of `b` in every proper quotient preserves coverage after at most
`b` deletions whenever the remaining system has an attainable sum. -/
theorem sums_eq_univ_of_removal_rank_le_three (M : Matroid E) (W V : E → Set G)
    (hr : rank M ≤ 3) (b : ℕ) (hsub : ∀ e, V e ⊆ W e)
    (hbudget : (∑ᶠ e, (W e \ V e).ncard) ≤ b) (hne : (sums M V).Nonempty)
    (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + b ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    sums M V = Set.univ := by
  apply sums_eq_univ_rank_le_three_of_forall_proper M V hr hne
  intro K hK
  have hloss := mass_removal_bound M W V (QuotientAddGroup.mk' K) hsub
  have h := hmargin K hK
  omega

theorem sums_eq_univ_of_valid_removal_rank_le_three (M : Matroid E) (W V : E → Set G)
    (hr : rank M ≤ 3) (b : ℕ) (hsub : ∀ e, V e ⊆ W e)
    (hbudget : (∑ᶠ e, (W e \ V e).ncard) ≤ b) (hv : Valid V)
    (hmargin : ∀ K : AddSubgroup G, K ≠ ⊤ →
      Nat.card (G ⧸ K) + rank M + b ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    sums M V = Set.univ :=
  sums_eq_univ_of_removal_rank_le_three M W V hr b hsub hbudget (sums_nonempty M V hv) hmargin

end SS3
