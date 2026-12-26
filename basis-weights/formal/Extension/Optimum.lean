import Extension.Optimal
import Extension.Blocks

/-! The stabilizer and the quotient tests belong to the optimal face itself. -/
noncomputable section
open Set Journal.Weights
open scoped Pointwise
namespace SS3

variable {E C G K : Type*} [Finite E] [AddCommGroup C] [LinearOrder C] [IsOrderedAddMonoid C]
  [AddCommGroup G] [Field K] {M : Matroid E} {c : E → C} {W : E → Set G}

def costGain (M : Matroid E) (c : E → C) (W : E → Set G) (L : AddSubgroup G) :=
  ∑ t ∈ costValues M c, quotientSpread (costLayerMinor M c t) W L

omit [IsOrderedAddMonoid C] in
theorem minCostSums_nonempty (M : Matroid E) (c : E → C)
    (hv : Valid W) : (minCostSums M c W).Nonempty := by
  obtain ⟨B,hB⟩ := exists_minCostBase M c
  choose f hf using hv
  exact ⟨_,B,hB,f,fun e _ => hf e,rfl⟩

/-- The test can be applied to each layer separately, even if the whole
    matroid has no representation over a common field. -/
def CostBlocks (M : Matroid E) (c : E → C) (W : E → Set G) : Prop :=
  ∀ t ∈ costValues M c, SharpBlock (costLayerMinor M c t)
    (project (periodQuotient (minCostSums M c W)) W)

theorem CostBlocks.quotient (h : CostBlocks M c W) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) :
    let S := minCostSums M c W
    1 + costGain M c W (periods S) ≤ (periodQuotient S '' S).ncard :=
  spread_blocks (N := costLayerMinor M c) (V := fun _ => W)
    (costValues M c) (minCostSums_eq_sum_costLayers M c W) (fun _ => hv) (fun _ => hf) h

theorem CostBlocks.bound (h : CostBlocks M c W) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) :
    let S := minCostSums M c W
    Nat.card (periods S) * (1 + costGain M c W (periods S)) ≤ S.ncard :=
  (Nat.mul_le_mul_left _ (h.quotient hv hf)).trans_eq (ncard_eq_card_periods_mul _).symm

theorem CostBlocks.cover [Finite G] (h : CostBlocks M c W) (hv : Valid W)
    (hm : ∀ L : AddSubgroup G, L ≠ ⊤ → Nat.card (G ⧸ L) ≤ 1 + costGain M c W L) :
    minCostSums M c W = univ := by
  apply full_of_all_quotients (minCostSums_nonempty M c hv)
  rintro L hL rfl
  exact (hm _ hL).trans (h.quotient hv (fun _ => Set.toFinite _))

omit [IsOrderedAddMonoid C] in
theorem LinearModel.costBlocks [CharZero K] (h : LinearModel M K) (c : E → C)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) : CostBlocks M c W := by
  intro t _ ha
  exact ((h.restrict _).contract _).spread_le (hv.project _)
    (fun e => (hf e).image _) ha

theorem LinearModel.optimum [CharZero K] (h : LinearModel M K) (c : E → C)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) :
    let S := minCostSums M c W
    Nat.card (periods S) * (1 + costGain M c W (periods S)) ≤ S.ncard :=
  (h.costBlocks c hv hf).bound hv hf

theorem LinearModel.optimum_target [Finite G] [CharZero K] (h : LinearModel M K)
    (hv : Valid W) (hm : ∀ L : AddSubgroup G, L ≠ ⊤ →
      Nat.card (G ⧸ L) ≤ 1 + costGain M c W L) (s : G) :
    ∃ B : Finset E, IsMinCostBase M c B ∧
      ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = s := by
  have hall := (h.costBlocks c hv (fun _ => Set.toFinite _)).cover hv hm
  exact (show s ∈ minCostSums M c W by rw [hall]; exact mem_univ _)

omit [IsOrderedAddMonoid C] in
theorem costBlocks_low_layers (M : Matroid E) (c : E → C) (hv : Valid W)
    (hf : ∀ e, (W e).Finite)
    (hs : ∀ t ∈ costValues M c, rank (costLayerMinor M c t) ≤ 3 ∨
      (rank (costLayerMinor M c t)✶ ≤ 3 ∧ ∃ w : E → G, W = fun e => {w e})) :
    CostBlocks M c W := by
  intro t ht ha
  apply spread_le_of_rank_or_single_corank (hv.project _) (fun e => (hf e).image _) ha
  rcases hs t ht with hr | ⟨hd,w,rfl⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hd,fun e => periodQuotient _ (w e), funext fun _ => image_singleton⟩

end SS3
