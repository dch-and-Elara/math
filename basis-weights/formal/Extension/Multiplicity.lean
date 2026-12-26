import SS3.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-! Deletion-robust list weights give multiplicity bounds and disjoint basis packings. -/

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- The underlying basis `B` admits a choice of labels with sum `s`. -/
def Hits (M : Matroid E) (W : E → Set G) (s : G) (B : Finset E) : Prop :=
  M.IsBase (B : Set E) ∧ ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = s

/-- Every target has a realization avoiding every deletion set within budget. -/
def Robust (M : Matroid E) (W : E → Set G) (b : ℕ) : Prop :=
  ∀ (Z : Set E), Z.ncard ≤ b → ∀ s : G,
    ∃ B : Finset E, Hits M W s B ∧ Disjoint (B : Set E) Z

variable {M : Matroid E} {W : E → Set G} {b : ℕ} {s : G}

theorem mem_sums_iff_exists_hits : s ∈ sums M W ↔ ∃ B : Finset E, Hits M W s B :=
  Iff.rfl

theorem Hits.card_eq_rank {B : Finset E} (hB : Hits M W s B) : B.card = rank M := by
  rw [← Set.ncard_coe_finset]
  exact congrArg ENat.toNat hB.1.encard_eq_eRank

private theorem finite_hits [M.Finite] : {B : Finset E | Hits M W s B}.Finite := by
  classical
  refine (Finset.finite_toSet M.ground_finite.toFinset.powerset).subset ?_
  intro B hB
  exact Finset.mem_powerset.mpr fun e he =>
    (M.ground_finite.mem_toFinset).mpr (hB.1.subset_ground he)

/-- Selecting one element of each realizing basis gives a deletion set meeting all of them. -/
theorem Robust.succ_le_ncard_hits [M.Finite] (h : Robust M W b) (hr : 0 < rank M) (s : G) :
    b + 1 ≤ {B : Finset E | Hits M W s B}.ncard := by
  classical
  let S : Set (Finset E) := {B | Hits M W s B}
  have : Finite S := (finite_hits (M := M) (W := W) (s := s)).to_subtype
  have hnonempty (B : S) : ∃ e : E, e ∈ (B : Finset E) := by
    have hB : Hits M W s B := B.property
    exact Finset.card_pos.mp (hB.card_eq_rank.symm ▸ hr)
  choose pick hpick using hnonempty
  by_contra! hfew
  have hZ : (Set.range pick).ncard ≤ b := calc
    (Set.range pick).ncard = (pick '' (Set.univ : Set S)).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set S).ncard := Set.ncard_image_le
    _ ≤ b := by simpa only [Set.ncard_univ, Nat.card_coe_set_eq] using Nat.lt_succ_iff.mp hfew
  obtain ⟨B, hB, havoid⟩ := h (Set.range pick) hZ s
  exact Set.disjoint_left.mp havoid (hpick ⟨B, hB⟩) ⟨⟨B, hB⟩, rfl⟩

/-- In positive rank, the deletion budget leaves room for a full basis in the ground set. -/
theorem Robust.budget_le_corank [M.Finite] (h : Robust M W b) (hr : 0 < rank M) :
    b ≤ M.E.ncard - rank M := by
  classical
  let ground := M.ground_finite.toFinset
  have hground : ground.card = M.E.ncard := (Set.ncard_eq_toFinset_card _ _).symm
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right b ground.card)
  have hZ : (Z : Set E) ⊆ M.E := fun _ he => (M.ground_finite.mem_toFinset).mp (hZsub he)
  have hbudget : (Z : Set E).ncard ≤ b := by
    rw [Set.ncard_coe_finset, hZcard]
    exact Nat.min_le_left _ _
  obtain ⟨B, hB, havoid⟩ := h Z hbudget 0
  have hremaining : (B : Set E) ⊆ M.E \ (Z : Set E) := fun _ he =>
    ⟨hB.1.subset_ground he, Set.disjoint_left.mp havoid he⟩
  have hcard := Set.ncard_le_ncard hremaining M.ground_finite.sdiff
  rw [Set.ncard_sdiff' hZ M.ground_finite, Set.ncard_coe_finset, Set.ncard_coe_finset,
    hB.card_eq_rank, hZcard, hground] at hcard
  omega

/-- Count pairs of a realizing basis and a disjoint `b`-subset of the ground set.
Projection onto the deletion set is surjective by robustness. -/
theorem Robust.choose_le_ncard_hits_mul [M.Finite] (h : Robust M W b) (s : G) :
    Nat.choose M.E.ncard b ≤
      {B : Finset E | Hits M W s B}.ncard * Nat.choose (M.E.ncard - rank M) b := by
  classical
  let ground := M.ground_finite.toFinset
  let realized := (finite_hits (M := M) (W := W) (s := s)).toFinset
  let deletions (B : Finset E) := (ground \ B).powersetCard b
  have hground : ground.card = M.E.ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have hrealized : realized.card = {B : Finset E | Hits M W s B}.ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  have hcount : (realized.sigma deletions).card =
      realized.card * Nat.choose (M.E.ncard - rank M) b := by
    rw [Finset.card_sigma]
    apply Finset.sum_const_nat
    intro B hB
    have hhit : Hits M W s B := (Set.Finite.mem_toFinset _).mp hB
    have hsub : B ⊆ ground := fun _ he => (M.ground_finite.mem_toFinset).mpr (hhit.1.subset_ground he)
    rw [show deletions B = (ground \ B).powersetCard b from rfl, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hsub, hground, hhit.card_eq_rank]
  have hcover : (ground.powersetCard b).card ≤ (realized.sigma deletions).card := by
    apply Finset.card_le_card_of_surjOn Sigma.snd
    intro Z hZ
    obtain ⟨hZsub, hZcard⟩ := Finset.mem_powersetCard.mp hZ
    obtain ⟨B, hB, havoid⟩ := h Z (by simp [hZcard]) s
    refine ⟨⟨B, Z⟩, Finset.mem_sigma.mpr ⟨(Set.Finite.mem_toFinset _).mpr hB, ?_⟩, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨fun e he =>
      Finset.mem_sdiff.mpr ⟨hZsub he, Set.disjoint_left.mp havoid.symm he⟩, hZcard⟩
  simpa only [Finset.card_powersetCard, hground, hcount, hrealized] using hcover

private theorem pack_hits_avoiding (h : Robust M W b) (targets : List G) (Z : Set E)
    (hbudget : targets ≠ [] → Z.ncard + (targets.length - 1) * rank M ≤ b) :
    ∃ bases : List (Finset E), List.Forall₂ (Hits M W) targets bases ∧
      bases.Pairwise (fun (B C : Finset E) => Disjoint (B : Set E) (C : Set E)) ∧
      ∀ B ∈ bases, Disjoint (B : Set E) Z := by
  induction targets generalizing Z with
  | nil => exact ⟨[], List.Forall₂.nil, List.Pairwise.nil, by simp⟩
  | cons s rest ih =>
    have hb : Z.ncard + rest.length * rank M ≤ b := by
      simpa using hbudget (List.cons_ne_nil s rest)
    obtain ⟨B, hB, havoid⟩ := h Z ((Nat.le_add_right _ _).trans hb) s
    have hnext : rest ≠ [] → (Z ∪ (B : Set E)).ncard + (rest.length - 1) * rank M ≤ b := by
      intro hrest
      have hunion := Set.ncard_union_le Z (B : Set E)
      rw [Set.ncard_coe_finset, hB.card_eq_rank] at hunion
      have hlen := Nat.sub_add_cancel (List.length_pos_iff.mpr hrest)
      have hmul : (rest.length - 1) * rank M + rank M = rest.length * rank M := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, hlen]
      omega
    obtain ⟨bases, hhits, hpair, hrest⟩ := ih (Z ∪ (B : Set E)) hnext
    refine ⟨B :: bases, List.Forall₂.cons hB hhits, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
    · intro C hC
      exact ((hrest C hC).mono_right Set.subset_union_right).symm
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact havoid
      · exact (hrest C hC).mono_right Set.subset_union_left

/-- Realize the targets in order by pairwise element-disjoint bases.
The budget pays for earlier bases before each new choice. Targets may repeat. -/
theorem Robust.pack_hits (h : Robust M W b) (targets : List G)
    (hbudget : (targets.length - 1) * rank M ≤ b) :
    ∃ bases : List (Finset E), List.Forall₂ (Hits M W) targets bases ∧
      bases.Pairwise (fun (B C : Finset E) => Disjoint (B : Set E) (C : Set E)) := by
  obtain ⟨bases, hhits, hpair, _⟩ := pack_hits_avoiding h targets ∅ (fun _ => by simpa using hbudget)
  exact ⟨bases, hhits, hpair⟩

end SS3
