import Extension.Profile
import Extension.Multiplicity
import Extension.Blocks

/-! Full rank outside every maximal coset survives deletion and gives robust coverage. -/

open Set
open scoped Matroid

namespace SS3

variable {E G : Type*} [AddCommGroup G] {M : Matroid E} {W : E → Set G} {b : ℕ}

/-- Outside each coset of a maximal proper subgroup, the elements with an admissible
label still span after deleting any set within budget. -/
def CoatomDeletionFullRank (M : Matroid E) (W : E → Set G) (b : ℕ) : Prop :=
  ∀ (L : AddSubgroup G), IsCoatom L → ∀ (g : G ⧸ L) (Z : Set E), Z.ncard ≤ b →
    rk M {e | e ∉ Z ∧ ∃ x ∈ W e, QuotientAddGroup.mk' L x ≠ g} = rank M

private theorem survival_rk_mono [M.RankFinite] {X Y : Set E} (hXY : X ⊆ Y) :
    rk M X ≤ rk M Y :=
  ENat.toNat_le_toNat (M.eRk_mono hXY) (M.isRkFinite_set Y).eRk_lt_top.ne

private theorem survival_rk_le_rank [M.RankFinite] (X : Set E) : rk M X ≤ rank M :=
  ENat.toNat_le_toNat (M.eRk_le_eRank X) (M.eRank_ne_top_iff.mpr inferInstance)

/-- A coset of a proper subgroup lies in a coset of a maximal proper subgroup. -/
theorem CoatomDeletionFullRank.rk_eq_of_ne_top [Finite G] [M.RankFinite]
    (h : CoatomDeletionFullRank M W b) {L : AddSubgroup G} (hL : L ≠ ⊤)
    (g : G ⧸ L) (Z : Set E) (hZ : Z.ncard ≤ b) :
    rk M {e | e ∉ Z ∧ ∃ x ∈ W e, QuotientAddGroup.mk' L x ≠ g} = rank M := by
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  obtain ⟨H, hH, hLH⟩ := (eq_top_or_exists_le_coatom L).resolve_left hL
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective L g
  refine le_antisymm (survival_rk_le_rank _) ?_
  rw [← h H hH (QuotientAddGroup.mk' H a) Z hZ]
  apply survival_rk_mono
  rintro e ⟨he, x, hx, hne⟩
  refine ⟨he, x, hx, fun heq => hne ?_⟩
  obtain ⟨y, hy, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' L).mp heq
  exact (QuotientAddGroup.mk'_eq_mk' H).mpr ⟨y, hLH hy, rfl⟩

/-- Avoiding any one coset gives a spanning subset of the undeleted ground. -/
theorem CoatomDeletionFullRank.rank_restrict_sdiff [Finite G] [Nontrivial G] [M.RankFinite]
    (h : CoatomDeletionFullRank M W b) {Z : Set E} (hZ : Z.ncard ≤ b) :
    rank (M ↾ (M.E \ Z)) = rank M := by
  let A := {e | e ∉ Z ∧ ∃ x ∈ W e, QuotientAddGroup.mk' (⊥ : AddSubgroup G) x ≠ 0}
  change rk M (M.E \ Z) = rank M
  refine le_antisymm (survival_rk_le_rank _) ?_
  calc
    rank M = rk M A := (h.rk_eq_of_ne_top bot_ne_top 0 Z hZ).symm
    _ = rk M (A ∩ M.E) := by rw [rk, rk, M.eRk_inter_ground]
    _ ≤ rk M (M.E \ Z) := survival_rk_mono (fun _ ⟨he, heE⟩ => ⟨heE, he.1⟩)

/-- Every quotient colour has zero mandatory count in the surviving matroid. -/
theorem CoatomDeletionFullRank.lowerExcess_restrict_sdiff [Finite G] [Nontrivial G] [M.RankFinite]
    (h : CoatomDeletionFullRank M W b) {Z : Set E} (hZ : Z.ncard ≤ b)
    {L : AddSubgroup G} (hL : L ≠ ⊤) :
    lowerExcess (M ↾ (M.E \ Z)) (project (QuotientAddGroup.mk' L) W) = rank M := by
  let N := M ↾ (M.E \ Z)
  let q := QuotientAddGroup.mk' L
  have hrank := h.rank_restrict_sdiff hZ
  have hz (g : G ⧸ L) : mandatory N (project q W) g = 0 := by
    have hsets : {e | ∃ x ∈ project q W e, x ≠ g} ∩ (M.E \ Z) =
        {e | e ∉ Z ∧ ∃ x ∈ W e, q x ≠ g} ∩ M.E := by
      ext e
      constructor
      · rintro ⟨⟨_, ⟨x, hx, rfl⟩, hne⟩, heE, heZ⟩
        exact ⟨⟨heZ, x, hx, hne⟩, heE⟩
      · rintro ⟨⟨heZ, x, hx, hne⟩, heE⟩
        exact ⟨⟨q x, ⟨x, hx, rfl⟩, hne⟩, heE, heZ⟩
    have hr : rk N {e | ∃ x ∈ project q W e, x ≠ g} = rank M := by
      rw [rk, Matroid.restrict_eRk_eq', hsets, Matroid.eRk_inter_ground]
      exact h.rk_eq_of_ne_top hL g Z hZ
    rw [mandatory, hr, hrank, Nat.sub_self]
  rw [show lowerExcess N (project q W) = rank N - ∑ᶠ g, mandatory N (project q W) g from rfl,
    finsum_congr hz, finsum_zero, Nat.sub_zero, hrank]

/-- A base realization in a spanning deletion restriction lifts with the same labels. -/
theorem Hits.of_restrict_sdiff [M.RankFinite] {Z : Set E} {s : G} {B : Finset E}
    (hB : Hits (M ↾ (M.E \ Z)) W s B) (hr : rank (M ↾ (M.E \ Z)) = rank M) :
    Hits M W s B ∧ Disjoint (B : Set E) Z := by
  have he : M.eRk (M.E \ Z) = M.eRank := by
    rw [← ENat.natCast_toNat_eq_self.mpr (M.isRkFinite_set (M.E \ Z)).eRk_lt_top.ne,
      ← ENat.natCast_toNat_eq_self.mpr (M.eRank_ne_top_iff.mpr inferInstance)]
    exact congrArg (fun n : ℕ => (n : ℕ∞)) hr
  have hspan : M.Spanning (M.E \ Z) :=
    (M.spanning_iff_eRk_le Set.sdiff_subset).mpr he.ge
  obtain ⟨hbase, hsub⟩ := hspan.isBase_restrict_iff.mp hB.1
  exact ⟨⟨hbase, hB.2⟩, Set.disjoint_left.mpr (fun _ heB => (hsub heB).2)⟩

/-- The rank threshold and maximal-coset deletion condition imply robust coverage
by list-weighted bases over a characteristic-zero representation. -/
theorem LinearModel.robust_of_coatom_deletion_full_rank [M.Finite] [Finite G] [Nontrivial G]
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (h : LinearModel M 𝕜) (hv : Valid W)
    (hr : Nat.card G - 1 ≤ rank M) (hdelete : CoatomDeletionFullRank M W b) : Robust M W b := by
  have hg : 1 < Nat.card G := Finite.one_lt_card
  -- The budget test uses `ncard`; deleting the whole ambient type at budget zero
  -- would contradict positive rank if that type were infinite.
  have hambient : (univ : Set E).ncard ≠ 0 := by
    intro hn
    have hzero := hdelete.rk_eq_of_ne_top (L := (⊥ : AddSubgroup G)) bot_ne_top 0 univ
      (by simp [hn])
    simp [rk] at hzero
    omega
  have : Finite E := Finite.of_finite_univ (Set.finite_of_ncard_ne_zero hambient)
  intro Z hZ s
  let N := M ↾ (M.E \ Z)
  have hcover : sums N W = univ := by
    apply ((h.restrict (M.E \ Z)).twoSided hv (fun _ => Set.toFinite _)).cover hv
    intro L hL
    calc
      Nat.card (G ⧸ L) ≤ Nat.card G :=
        Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective L)
      _ ≤ 1 + rank M := by omega
      _ ≤ 1 + quotientSpread N W L := by
        apply Nat.add_le_add_left
        rw [← hdelete.lowerExcess_restrict_sdiff hZ hL]
        exact le_max_right _ _
  have hs : s ∈ sums N W := hcover.symm ▸ mem_univ s
  obtain ⟨B, hB⟩ := mem_sums_iff_exists_hits.mp hs
  exact ⟨B, hB.of_restrict_sdiff (hdelete.rank_restrict_sdiff hZ)⟩

end SS3
