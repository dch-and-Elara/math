import Extension.Convex

/-! Extremal counts on coordinate groups of a homogeneous M-convex support. -/

open Set
open scoped BigOperators

namespace SS3

private theorem convex_base_inter_le_rk {E : Type*} [Finite E] {M : Matroid E}
    {B X : Set E} (hB : M.IsBase B) : (B ∩ X).ncard ≤ rk M X := by
  have hI := hB.indep.subset (inter_subset_left : B ∩ X ⊆ B)
  exact ENat.toNat_le_toNat (hI.encard_le_eRk_of_subset inter_subset_right)
    (M.isRkFinite_set X).eRk_lt_top.ne

private theorem convex_exists_base_inter_eq_rk {E : Type*} {M : Matroid E}
    {X : Set E} (hX : X ⊆ M.E) : ∃ B, M.IsBase B ∧ (B ∩ X).ncard = rk M X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  obtain ⟨B, hB, rfl⟩ := hI.exists_isBase
  exact ⟨B, hB, congrArg ENat.toNat hI.encard_eq_eRk⟩

variable {ι : Type*} [Fintype ι] {F : Set (ι → ℕ)} {r : ℕ}

/-- The rank of a coordinate group is its largest total count on the support. -/
theorem convexCopyMatroid_groupCount_greatest (hF : HomogeneousMConvex F r) (J : Finset ι) :
    IsGreatest ((fun a : ι → ℕ => ∑ i ∈ J, a i) '' F)
      (rk (convexCopyMatroid hF) (Prod.fst ⁻¹' (J : Set ι))) := by
  constructor
  · obtain ⟨B, hB, hcount⟩ := convex_exists_base_inter_eq_rk
      (M := convexCopyMatroid hF) (X := Prod.fst ⁻¹' (J : Set ι)) (by simp)
    exact ⟨convexCopyCounts B, (convexCopyMatroid_isBase_iff hF B).mp hB,
      (sum_convexCopyCounts_group B J).trans hcount⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨B, hB, rfl⟩ := exists_isBase_convexCopyCounts hF ha
    exact (sum_convexCopyCounts_group B J).le.trans (convex_base_inter_le_rk hB)

/-- The smallest group count is the degree minus the rank of its complement. -/
theorem convexCopyMatroid_groupCount_least (hF : HomogeneousMConvex F r) (J : Finset ι) :
    IsLeast ((fun a : ι → ℕ => ∑ i ∈ J, a i) '' F)
      (r - rk (convexCopyMatroid hF) (Prod.fst ⁻¹' (J : Set ι))ᶜ) := by
  let X : Set (ι × Fin r) := Prod.fst ⁻¹' (J : Set ι)
  have hpartition {B : Set (ι × Fin r)} (hB : (convexCopyMatroid hF).IsBase B) :
      ∑ i ∈ J, convexCopyCounts B i = r - (B ∩ Xᶜ).ncard := by
    have hcard : B.ncard = r := by
      rw [Set.ncard_def, hB.encard_eq_eRank, ← rank, convexCopyMatroid_rank]
    rw [sum_convexCopyCounts_group]
    change (B ∩ X).ncard = r - (B ∩ Xᶜ).ncard
    rw [← sdiff_compl]
    exact (Set.ncard_sdiff'').trans (congrArg (· - (B ∩ Xᶜ).ncard) hcard)
  constructor
  · obtain ⟨B, hB, hcount⟩ := convex_exists_base_inter_eq_rk
      (M := convexCopyMatroid hF) (X := Xᶜ) (by simp)
    exact ⟨convexCopyCounts B, (convexCopyMatroid_isBase_iff hF B).mp hB,
      (hpartition hB).trans (congrArg (r - ·) hcount)⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨B, hB, rfl⟩ := exists_isBase_convexCopyCounts hF ha
    exact (Nat.sub_le_sub_left (convex_base_inter_le_rk (X := Xᶜ) hB) r).trans
      (hpartition hB).ge

end SS3
