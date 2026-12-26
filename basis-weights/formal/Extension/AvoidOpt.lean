import Extension.Optimum
import Apps.Forbidden

/-! Lower bounds for the number of distinct allowed sums at minimum cost. -/
open Set Journal.Weights
namespace SS3
variable {G E C K : Type*} [AddCommGroup G] [Finite G]

/-- Charge one allowed point to each coset that survives the forbidden set. -/
theorem occupied_cosets_le_outside (S F : Set G) :
    (periodQuotient S '' S).ncard ≤ (S \ F).ncard + forbiddenCosetCount (periods S) F := by
  let q := periodQuotient S
  have hs : q '' S ⊆ (q '' (S \ F)) ∪ (q '' core (periods S) F) := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : ∀ y ∈ periods S, x+y ∈ F
    · exact Or.inr ⟨x,h,rfl⟩
    push Not at h
    obtain ⟨y,hy,hf⟩ := h
    exact Or.inl ⟨x+y,⟨(mem_periods.mp hy x).mpr hx,hf⟩,
      ((QuotientAddGroup.mk'_eq_mk' _).mpr ⟨y,hy,rfl⟩).symm⟩
  exact (ncard_le_ncard hs).trans ((ncard_union_le _ _).trans (Nat.add_le_add_right ncard_image_le _))

variable [Finite E] [AddCommGroup C] [LinearOrder C] [IsOrderedAddMonoid C]
  [Field K] [CharZero K] {M : Matroid E} {c : E → C} {W : E → Set G}

theorem CostBlocks.avoid (h : CostBlocks M c W) (hv : Valid W) (F : Set G) (u : ℕ)
    (hF : ∀ L : AddSubgroup G,
      u + forbiddenCosetCount L F ≤ 1 + costGain M c W L ∨
      u + F.ncard ≤ Nat.card L * (1 + costGain M c W L)) :
    u ≤ (minCostSums M c W \ F).ncard := by
  let S := minCostSums M c W
  rcases hF (periods S) with hc | hp
  · have ht := hc.trans ((h.quotient hv (fun _ => Set.toFinite _)).trans
      (occupied_cosets_le_outside S F))
    exact Nat.le_of_add_le_add_right ht
  · have ht := hp.trans (h.bound hv (fun _ => Set.toFinite _))
    have hs : S ⊆ (S \ F) ∪ F := by tauto_set
    exact Nat.le_of_add_le_add_right (ht.trans
      ((ncard_le_ncard hs).trans (ncard_union_le _ _)))

theorem LinearModel.optimum_avoid (h : LinearModel M K) (hv : Valid W) (F : Set G) (u : ℕ)
    (hF : ∀ L : AddSubgroup G,
      u + forbiddenCosetCount L F ≤ 1 + costGain M c W L ∨
      u + F.ncard ≤ Nat.card L * (1 + costGain M c W L)) :
    u ≤ (minCostSums M c W \ F).ncard :=
  (h.costBlocks c hv (fun _ => Set.toFinite _)).avoid hv F u hF

end SS3
