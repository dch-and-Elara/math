import Extension.OptimalSplit
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2

/-! Equal-cost layers of a finite matroid and the sumset of its minimum-cost bases. -/

open Set
open scoped Classical Matroid Pointwise

namespace SS3

variable {E C G : Type*} [LinearOrder C]

/-- The ground elements with cost at most `t`. -/
def costPrefix (M : Matroid E) (c : E → C) (t : C) : Set E := {e ∈ M.E | c e ≤ t}

/-- The ground elements with cost strictly below `t`. -/
def costStrictPrefix (M : Matroid E) (c : E → C) (t : C) : Set E := {e ∈ M.E | c e < t}

/-- Restrict to the current prefix and contract the strictly cheaper prefix. -/
def costLayerMinor (M : Matroid E) (c : E → C) (t : C) : Matroid E :=
  (M ↾ costPrefix M c t) ／ costStrictPrefix M c t

theorem costLayerMinor_eq_restrict (M : Matroid E) (c : E → C) (t : C) :
    costLayerMinor M c t = (M ／ costStrictPrefix M c t) ↾ {e ∈ M.E | c e = t} := by
  have hsub : costStrictPrefix M c t ⊆ costPrefix M c t := fun _ he => ⟨he.1, he.2.le⟩
  rw [costLayerMinor, Matroid.restrict_contract_eq_contract_restrict M hsub]
  congr 1
  ext e
  change (e ∈ M.E ∧ c e ≤ t) ∧ ¬ (e ∈ M.E ∧ c e < t) ↔ e ∈ M.E ∧ c e = t
  by_cases he : e ∈ M.E <;> simp [he, le_antisymm_iff, not_lt]

@[simp] theorem costLayerMinor_ground (M : Matroid E) (c : E → C) (t : C) :
    (costLayerMinor M c t).E = {e ∈ M.E | c e = t} := by
  rw [costLayerMinor_eq_restrict, Matroid.restrict_ground_eq]

/-- The distinct costs attained on the ground set. -/
noncomputable def costValues (M : Matroid E) [M.Finite] (c : E → C) : Finset C :=
  M.ground_finite.toFinset.image c

@[simp] theorem mem_costValues (M : Matroid E) [M.Finite] (c : E → C) (t : C) :
    t ∈ costValues M c ↔ ∃ e ∈ M.E, c e = t := by
  simp [costValues]

/-- The distinct attained costs in increasing order. -/
noncomputable def costLevels (M : Matroid E) [M.Finite] (c : E → C) : List C :=
  (costValues M c).sort

theorem costLevels_sorted (M : Matroid E) [M.Finite] (c : E → C) :
    (costLevels M c).Pairwise (· < ·) := by
  unfold costLevels
  exact ((Finset.pairwise_sort _ (· ≤ ·)).sortedLE.sortedLT_of_nodup (Finset.sort_nodup _ _)).pairwise

@[simp] theorem mem_costLevels (M : Matroid E) [M.Finite] (c : E → C) (t : C) :
    t ∈ costLevels M c ↔ ∃ e ∈ M.E, c e = t := by
  rw [← List.mem_toFinset, costLevels, Finset.sort_toFinset, mem_costValues]

/-- The layer minors on the original ambient type, in increasing cost order. -/
noncomputable def costLayerMinors (M : Matroid E) [M.Finite] (c : E → C) : List (Matroid E) :=
  (costLevels M c).map (costLayerMinor M c)

private theorem costLayerMinor_contract_prefix (M : Matroid E) (c : E → C) {t u : C}
    (htu : t < u) : costLayerMinor (M ／ costPrefix M c t) c u = costLayerMinor M c u := by
  let P := costPrefix M c t
  have hP : P ⊆ costStrictPrefix M c u := fun _ he => ⟨he.1, he.2.trans_lt htu⟩
  have hR : P ⊆ costPrefix M c u := fun _ he => ⟨(hP he).1, (hP he).2.le⟩
  have hle : costPrefix (M ／ P) c u = costPrefix M c u \ P := by
    ext e
    change (e ∈ (M ／ P).E ∧ c e ≤ u) ↔ (e ∈ M.E ∧ c e ≤ u) ∧ e ∉ P
    rw [Matroid.contract_ground, mem_sdiff]
    tauto
  have hlt : costStrictPrefix (M ／ P) c u = costStrictPrefix M c u \ P := by
    ext e
    change (e ∈ (M ／ P).E ∧ c e < u) ↔ (e ∈ M.E ∧ c e < u) ∧ e ∉ P
    rw [Matroid.contract_ground, mem_sdiff]
    tauto
  change costLayerMinor (M ／ P) c u = _
  rw [costLayerMinor, hle, hlt, ← Matroid.restrict_contract_eq_contract_restrict M hR,
    Matroid.contract_contract, union_sdiff_self, union_eq_self_of_subset_left hP]
  rfl

private theorem costPrefix_separated (M : Matroid E) (c : E → C) (t : C) :
    ∀ x ∈ costPrefix M c t, ∀ y ∈ M.E \ costPrefix M c t, c x < c y :=
  fun _ hx _ hy => hx.2.trans_lt (lt_of_not_ge (fun h => hy.2 ⟨hy.1, h⟩))

private theorem costPrefix_subset_ground (M : Matroid E) (c : E → C) (t : C) :
    costPrefix M c t ⊆ M.E := fun _ he => he.1

private theorem head_le_cost {M : Matroid E} {c : E → C} {t : C} {ts : List C}
    (hs : (t :: ts).Pairwise (· < ·)) (hc : ∀ e ∈ M.E, c e ∈ t :: ts) :
    ∀ e ∈ M.E, t ≤ c e := by
  intro e he
  rcases List.mem_cons.1 (hc e he) with h | h
  · exact h.ge
  · exact ((List.pairwise_cons.1 hs).1 _ h).le

private theorem tail_covers_contract {M : Matroid E} {c : E → C} {t : C} {ts : List C}
    (hc : ∀ e ∈ M.E, c e ∈ t :: ts) : ∀ e ∈ (M ／ costPrefix M c t).E, c e ∈ ts := by
  intro e he
  rw [Matroid.contract_ground] at he
  exact (List.mem_cons.1 (hc e he.1)).resolve_left (fun h => he.2 ⟨he.1, h.le⟩)

private theorem costLayerMinor_of_head {M : Matroid E} {c : E → C} {t : C}
    (ht : ∀ e ∈ M.E, t ≤ c e) : costLayerMinor M c t = M ↾ costPrefix M c t := by
  have hempty : costStrictPrefix M c t = ∅ := eq_empty_iff_forall_notMem.2
    (fun e he => (not_lt_of_ge (ht e he.1)) he.2)
  rw [costLayerMinor, hempty, Matroid.contract_empty]

private theorem map_costLayerMinor_contract {M : Matroid E} {c : E → C} {t : C} {ts : List C}
    (hs : (t :: ts).Pairwise (· < ·)) :
    ts.map (costLayerMinor (M ／ costPrefix M c t) c) = ts.map (costLayerMinor M c) :=
  List.map_congr_left (fun u hu => costLayerMinor_contract_prefix M c ((List.pairwise_cons.1 hs).1 u hu))

variable [AddCommGroup C]

/-- Every base is minimum-cost on a matroid whose ground elements have a common cost. -/
theorem isMinCostBase_iff_of_constant (M : Matroid E) (c : E → C) (t : C)
    (ht : ∀ e ∈ M.E, c e = t) (B : Finset E) : IsMinCostBase M c B ↔ M.IsBase (B : Set E) := by
  refine ⟨And.left, fun hB => ⟨hB, fun A hA => ?_⟩⟩
  have hcard := hB.encard_eq_encard_of_isBase hA
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_inj] at hcard
  have hsum (K : Finset E) (hK : M.IsBase (K : Set E)) : (∑ e ∈ K, c e) = K.card • t := by
    rw [Finset.sum_congr rfl (fun e he => ht e (hK.subset_ground he)), Finset.sum_const]
  rw [hsum B hB, hsum A hA, hcard]

private theorem isMinCostBase_iff_of_empty_ground (M : Matroid E) (c : E → C)
    (hE : M.E = ∅) (B : Finset E) : IsMinCostBase M c B ↔ B = ∅ := by
  have hempty : ∀ A : Finset E, M.IsBase (A : Set E) → A = ∅ := by
    intro A hA
    have h := hA.subset_ground
    rw [hE, subset_empty_iff, Finset.coe_eq_empty] at h
    exact h
  refine ⟨fun h => hempty B h.1, ?_⟩
  rintro rfl
  have hbase : M.IsBase (∅ : Set E) := by
    simpa [hE] using (Matroid.ground_indep_iff_isBase (M := M)).1
      (show M.Indep M.E from hE.symm ▸ M.empty_indep)
  exact ⟨by simpa using hbase, fun A hA => (hempty A hA).symm ▸ le_rfl⟩

variable [IsOrderedAddMonoid C]

private theorem isMinCostBase_iff_layer_union (c : E → C) (ts : List C) (M : Matroid E)
    [M.Finite] (hs : ts.Pairwise (· < ·)) (hc : ∀ e ∈ M.E, c e ∈ ts) (B : Finset E) :
    IsMinCostBase M c B ↔ ∃ parts : List (Finset E),
      List.Forall₂ (fun N A => N.IsBase (A : Set E)) (ts.map (costLayerMinor M c)) parts ∧
        B = parts.foldr (· ∪ ·) ∅ := by
  induction ts generalizing M B with
  | nil =>
    have hE : M.E = ∅ := eq_empty_iff_forall_notMem.2 (fun e he => by simpa using hc e he)
    rw [isMinCostBase_iff_of_empty_ground M c hE]
    simp
  | cons t ts ih =>
    have ht := head_le_cost hs hc
    have hconstant : ∀ e ∈ (M ↾ costPrefix M c t).E, c e = t :=
      fun e he => le_antisymm he.2 (ht e he.1)
    rw [isMinCostBase_iff_split M c B (costPrefix_subset_ground M c t) (costPrefix_separated M c t)]
    simp only [List.map_cons, costLayerMinor_of_head ht, List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨A, D, hA, hD, rfl⟩
      obtain ⟨parts, hp, rfl⟩ := (ih _ hs.tail (tail_covers_contract hc) _).1 hD
      rw [map_costLayerMinor_contract hs] at hp
      exact ⟨A :: parts, ⟨A, parts, hA.1, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨A, parts, hA, hp, rfl⟩, rfl⟩
      rw [← map_costLayerMinor_contract hs] at hp
      exact ⟨A, parts.foldr (· ∪ ·) ∅,
        (isMinCostBase_iff_of_constant _ c t hconstant A).2 hA,
        (ih _ hs.tail (tail_covers_contract hc) _).2 ⟨parts, hp, rfl⟩, rfl⟩

/-- The minimum-cost bases are exactly the unions of one base from each cost layer. -/
theorem isMinCostBase_iff_costLayerBases (M : Matroid E) [M.Finite] (c : E → C) (B : Finset E) :
    IsMinCostBase M c B ↔ ∃ parts : List (Finset E),
      List.Forall₂ (fun N A => N.IsBase (A : Set E)) (costLayerMinors M c) parts ∧
        B = parts.foldr (· ∪ ·) ∅ :=
  isMinCostBase_iff_layer_union c (costLevels M c) M (costLevels_sorted M c)
    (fun e he => (mem_costLevels M c _).2 ⟨e, he, rfl⟩) B

/-- At every threshold, a minimum-cost base meets the prefix in a basis of the prefix. -/
theorem IsMinCostBase.isBasis_costPrefix {M : Matroid E} {c : E → C} {B : Finset E}
    (hB : IsMinCostBase M c B) (t : C) : M.IsBasis ((B : Set E) ∩ costPrefix M c t) (costPrefix M c t) :=
  hB.isBasis_inter (costPrefix_subset_ground M c t) (costPrefix_separated M c t)

variable [AddCommGroup G]

omit [IsOrderedAddMonoid C] in
private theorem minCostSums_eq_sums_of_constant (M : Matroid E) (c : E → C) (t : C)
    (ht : ∀ e ∈ M.E, c e = t) (W : E → Set G) : minCostSums M c W = sums M W := by
  ext s
  simp only [minCostSums, sums, mem_ofPred_eq, isMinCostBase_iff_of_constant M c t ht]

private theorem minCostSums_eq_layer_list (c : E → C) (W : E → Set G) (ts : List C)
    (M : Matroid E) [M.Finite] (hs : ts.Pairwise (· < ·)) (hc : ∀ e ∈ M.E, c e ∈ ts) :
    minCostSums M c W = ((ts.map (costLayerMinor M c)).map (fun N => sums N W)).sum := by
  induction ts generalizing M with
  | nil =>
    have hE : M.E = ∅ := eq_empty_iff_forall_notMem.2 (fun e he => by simpa using hc e he)
    ext s
    simp [minCostSums, isMinCostBase_iff_of_empty_ground M c hE, Set.mem_zero, eq_comm]
  | cons t ts ih =>
    have ht := head_le_cost hs hc
    have hconstant : ∀ e ∈ (M ↾ costPrefix M c t).E, c e = t :=
      fun e he => le_antisymm he.2 (ht e he.1)
    rw [minCostSums_split M c W (costPrefix_subset_ground M c t) (costPrefix_separated M c t),
      minCostSums_eq_sums_of_constant _ c t hconstant W,
      ih _ hs.tail (tail_covers_contract hc), map_costLayerMinor_contract hs]
    simp [costLayerMinor_of_head ht]

/-- The minimum-cost sumset is the pointwise sum of the ordered layer sumsets. -/
theorem minCostSums_eq_costLayerMinors_sum (M : Matroid E) [M.Finite] (c : E → C)
    (W : E → Set G) : minCostSums M c W = ((costLayerMinors M c).map (fun N => sums N W)).sum :=
  minCostSums_eq_layer_list c W (costLevels M c) M (costLevels_sorted M c)
    (fun e he => (mem_costLevels M c _).2 ⟨e, he, rfl⟩)

/-- The same pointwise sum indexed by the distinct attained costs. -/
theorem minCostSums_eq_sum_costLayers (M : Matroid E) [M.Finite] (c : E → C)
    (W : E → Set G) : minCostSums M c W = ∑ t ∈ costValues M c, sums (costLayerMinor M c t) W := by
  rw [minCostSums_eq_costLayerMinors_sum, costLayerMinors, costLevels, List.map_map]
  exact ((Finset.sort_perm_toList (costValues M c) (· ≤ ·)).map _).sum_eq.trans
    (Finset.sum_map_toList _ _)

end SS3
