import SS3.Defs

/-! Minimum-cost bases and the split at a strictly separated cost prefix. -/

open Set
open scoped Classical Matroid Pointwise

namespace SS3

variable {E C G : Type*}

/-- A base whose total cost is at most the total cost of every base. -/
def IsMinCostBase [AddCommMonoid C] [LE C] (M : Matroid E) (c : E → C) (B : Finset E) : Prop :=
  M.IsBase (B : Set E) ∧
    ∀ A : Finset E, M.IsBase (A : Set E) → (∑ e ∈ B, c e) ≤ ∑ e ∈ A, c e

/-- List-weight sums realized by minimum-cost bases. -/
def minCostSums [AddCommMonoid C] [LE C] [AddCommGroup G]
    (M : Matroid E) (c : E → C) (W : E → Set G) : Set G :=
  {s | ∃ B : Finset E, IsMinCostBase M c B ∧
    ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = s}

theorem exists_minCostBase [AddCommMonoid C] [LinearOrder C] (M : Matroid E) [M.Finite]
    (c : E → C) : ∃ B, IsMinCostBase M c B := by
  let bases := M.ground_finite.toFinset.powerset.filter (fun B : Finset E => M.IsBase (B : Set E))
  have hmem (B : Finset E) : B ∈ bases ↔ M.IsBase (B : Set E) := by
    simp only [bases, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun hB => ⟨fun e he => M.ground_finite.mem_toFinset.2
      (hB.subset_ground he), hB⟩⟩
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hnonempty : bases.Nonempty := ⟨hB.finite.toFinset, (hmem _).2 (by simpa using hB)⟩
  obtain ⟨A, hA, hmin⟩ := bases.exists_min_image (fun B => ∑ e ∈ B, c e) hnonempty
  exact ⟨A, (hmem _).1 hA, fun K hK => hmin _ ((hmem _).2 hK)⟩

private theorem base_exchange_into_prefix {M : Matroid E} {B F : Set E}
    (hB : M.IsBase B) (hF : F ⊆ M.E) (h : ¬ M.IsBasis (B ∩ F) F) :
    ∃ x ∈ F \ B, ∃ y ∈ B \ F, M.IsBase (insert x (B \ {y})) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis F hF
  obtain ⟨x, hx, hxInd⟩ := (hB.indep.inter_right F).exists_insert_of_not_isBasis inter_subset_right h hI
  have hxF := hI.subset hx.1
  have hxB : x ∉ B := fun hb => hx.2 ⟨hb, hxF⟩
  obtain ⟨D, hD, hsub, hsup⟩ := hxInd.exists_isBase_subset_union_isBase hB
  have hxD := hsub (mem_insert x _)
  have hdiff : D \ B = {x} := by
    have hDB : D ⊆ insert x B := hsup.trans (by simp [insert_union])
    exact subset_antisymm (fun e he => (mem_insert_iff.1 (hDB he.1)).resolve_right he.2)
      (singleton_subset_iff.2 ⟨hxD, hxB⟩)
  obtain ⟨y, hy, heq⟩ := hD.eq_exchange_of_sdiff_eq_singleton hB hdiff
  have hyF : y ∉ F := fun hyF => hy.2 (hsub (mem_insert_of_mem _ ⟨hy.1, hyF⟩))
  have hrepl : insert x (B \ {y}) = D := by
    rw [heq]
    ext e
    by_cases hex : e = x
    · subst e
      simp [hxD]
    · by_cases hey : e = y
      · subst e
        simp [hex, hy.2]
      · simp [hex, hey]
  exact ⟨x, ⟨hxF, hxB⟩, y, ⟨hy.1, hyF⟩, hrepl.symm ▸ hD⟩

variable [AddCommGroup C] [LinearOrder C] [IsOrderedAddMonoid C]

/-- A strictly cheaper prefix contains a full basis in every minimum-cost base. -/
theorem IsMinCostBase.isBasis_inter {M : Matroid E} {c : E → C} {B : Finset E}
    (hB : IsMinCostBase M c B) {F : Set E} (hF : F ⊆ M.E)
    (hsep : ∀ x ∈ F, ∀ y ∈ M.E \ F, c x < c y) : M.IsBasis ((B : Set E) ∩ F) F := by
  by_contra h
  obtain ⟨x, hx, y, hy, hbase⟩ := base_exchange_into_prefix hB.1 hF h
  have hyB : y ∈ B := hy.1
  have hxB : x ∉ B := hx.2
  have hnew : M.IsBase ((insert x (B.erase y) : Finset E) : Set E) := by
    simpa only [Finset.coe_insert, Finset.coe_erase] using hbase
  have hmin := hB.2 _ hnew
  rw [Finset.sum_insert (fun hx' => hxB (Finset.mem_of_mem_erase hx')),
    ← Finset.add_sum_erase B c hyB, add_le_add_iff_right] at hmin
  exact (not_lt_of_ge hmin) (hsep x hx.1 y ⟨hB.1.subset_ground hy.1, hy.2⟩)

private theorem union_base_of_split {M : Matroid E} {F A D : Set E}
    (hA : M.IsBasis A F) (hD : (M ／ F).IsBase D) : M.IsBase (A ∪ D) := by
  have hAD : M.Indep (A ∪ D) := by
    rw [union_comm]
    exact (hA.contract_indep_iff.1 hD.indep).1
  apply hAD.isBase_of_maximal
  intro K hK hsub
  have hAK : A ⊆ K := subset_union_left.trans hsub
  have hKAF : K ∩ F = A := hA.inter_eq_of_subset_indep hAK hK
  have hKD : (M ／ F).Indep (K \ F) := hA.contract_indep_sdiff_iff.2
    (hK.subset (union_subset sdiff_subset hAK))
  have hDK : D ⊆ K \ F := fun e he => ⟨hsub (mem_union_right _ he),
    (hD.subset_ground he).2⟩
  rw [← hKAF, hD.eq_of_subset_indep hKD hDK, inter_union_sdiff]

private theorem split_disjoint {M : Matroid E} {F : Set E} {A D : Finset E}
    (hA : (M ↾ F).IsBase (A : Set E)) (hD : (M ／ F).IsBase (D : Set E)) : Disjoint A D :=
  Finset.disjoint_left.2 fun _ heA heD => (hD.subset_ground heD).2 (hA.subset_ground heA)

private theorem split_of_minCostBase {M : Matroid E} {c : E → C} {B : Finset E}
    (hB : IsMinCostBase M c B) {F : Set E} (hF : F ⊆ M.E)
    (hsep : ∀ x ∈ F, ∀ y ∈ M.E \ F, c x < c y) :
    ∃ A D : Finset E, IsMinCostBase (M ↾ F) c A ∧ IsMinCostBase (M ／ F) c D ∧
      B = A ∪ D := by
  let A := B.filter (· ∈ F)
  let D := B.filter (· ∉ F)
  have hAeq : (A : Set E) = (B : Set E) ∩ F := Finset.coe_filter _ _
  have hDeq : (D : Set E) = (B : Set E) \ F := Finset.coe_filter _ _
  have hBsplit : B = A ∪ D := by ext e; simp [A, D]; tauto
  have hA : M.IsBasis (A : Set E) F := hAeq.symm ▸ hB.isBasis_inter hF hsep
  have hD : (M ／ F).IsBase (D : Set E) := by
    rw [hDeq, ← Matroid.isBasis_ground_iff, Matroid.contract_ground]
    refine hB.1.isBasis_ground.contract_isBasis hA ?_
    rw [hAeq, sdiff_union_inter]
    exact hB.1.indep
  have hA' := hA.isBase_restrict
  have hcost := Finset.sum_union (f := c) (split_disjoint hA' hD)
  rw [← hBsplit] at hcost
  refine ⟨A, D, ⟨hA', ?_⟩, ⟨hD, ?_⟩, hBsplit⟩
  · intro X hX
    have hXD : M.IsBase ((X ∪ D : Finset E) : Set E) := by
      rw [Finset.coe_union]
      exact union_base_of_split ((Matroid.isBase_restrict_iff hF).1 hX) hD
    have hmin := hB.2 _ hXD
    rwa [hcost, Finset.sum_union (split_disjoint hX hD), add_le_add_iff_right] at hmin
  · intro Y hY
    have hAY : M.IsBase ((A ∪ Y : Finset E) : Set E) := by
      rw [Finset.coe_union]
      exact union_base_of_split hA hY
    have hmin := hB.2 _ hAY
    rwa [hcost, Finset.sum_union (split_disjoint hA' hY), add_le_add_iff_left] at hmin

/-- Minimum-cost bases split into minimum-cost bases on the two minors. -/
theorem isMinCostBase_iff_split (M : Matroid E) [M.Finite] (c : E → C) (B : Finset E)
    {F : Set E} (hF : F ⊆ M.E) (hsep : ∀ x ∈ F, ∀ y ∈ M.E \ F, c x < c y) :
    IsMinCostBase M c B ↔
      ∃ A D : Finset E, IsMinCostBase (M ↾ F) c A ∧ IsMinCostBase (M ／ F) c D ∧
        B = A ∪ D := by
  refine ⟨fun h => split_of_minCostBase h hF hsep, ?_⟩
  rintro ⟨A, D, hA, hD, rfl⟩
  obtain ⟨B, hB⟩ := exists_minCostBase M c
  obtain ⟨X, Y, hX, hY, rfl⟩ := split_of_minCostBase hB hF hsep
  refine ⟨?_, fun K hK => le_trans ?_ (hB.2 _ hK)⟩
  · rw [Finset.coe_union]
    exact union_base_of_split ((Matroid.isBase_restrict_iff hF).1 hA.1) hD.1
  · rw [Finset.sum_union (split_disjoint hA.1 hD.1), Finset.sum_union (split_disjoint hX.1 hY.1)]
    exact add_le_add (hA.2 _ hX.1) (hD.2 _ hY.1)

/-- List-weight sums respect the split into the cheaper restriction and its contraction. -/
theorem minCostSums_split [AddCommGroup G] (M : Matroid E) [M.Finite] (c : E → C)
    (W : E → Set G) {F : Set E} (hF : F ⊆ M.E)
    (hsep : ∀ x ∈ F, ∀ y ∈ M.E \ F, c x < c y) :
    minCostSums M c W = minCostSums (M ↾ F) c W + minCostSums (M ／ F) c W := by
  ext s
  constructor
  · rintro ⟨B, hB, f, hf, hsum⟩
    obtain ⟨A, D, hA, hD, rfl⟩ := (isMinCostBase_iff_split M c B hF hsep).1 hB
    exact Set.mem_add.2 ⟨_, ⟨A, hA, f, fun e he => hf e (Finset.mem_union_left _ he), rfl⟩,
      _, ⟨D, hD, f, fun e he => hf e (Finset.mem_union_right _ he), rfl⟩,
      (Finset.sum_union (split_disjoint hA.1 hD.1)).symm.trans hsum⟩
  · intro hs
    obtain ⟨x, ⟨A, hA, f, hf, rfl⟩, y, ⟨D, hD, g, hg, rfl⟩, rfl⟩ := Set.mem_add.1 hs
    let w (e : E) := if e ∈ A then f e else g e
    have hright : ∀ e ∈ D, e ∉ A := fun e heD heA =>
      Finset.disjoint_left.1 (split_disjoint hA.1 hD.1) heA heD
    refine ⟨A ∪ D, (isMinCostBase_iff_split M c _ hF hsep).2 ⟨A, D, hA, hD, rfl⟩, w, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.1 he with heA | heD
      · simpa only [w, ite_eq_left heA] using hf e heA
      · simpa only [w, ite_eq_right (hright e heD)] using hg e heD
    · rw [Finset.sum_union (split_disjoint hA.1 hD.1)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun e he => ite_eq_left he))
        (Finset.sum_congr rfl (fun e he => ite_eq_right (hright e he)))

end SS3
