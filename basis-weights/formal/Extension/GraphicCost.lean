import Extension.Graphic
import Extension.Optimum

/-! Weight sums on the minimum-cost spanning trees of a connected graph. -/

open Set Journal.Weights
open scoped Matroid Pointwise

namespace SS3

variable {E V C G : Type*}

/-- A connected spanning selection with exactly `|V| - 1` edges. -/
def IsSpanningTree (a b : E → V) (T : Finset E) : Prop :=
  T.card = Nat.card V - 1 ∧ IncidenceConnected a b (T : Set E)

/-- A spanning tree with minimum total cost among all spanning trees. -/
def IsMinCostSpanningTree [AddCommMonoid C] [LE C] (a b : E → V) (c : E → C) (T : Finset E) : Prop :=
  IsSpanningTree a b T ∧
    ∀ U : Finset E, IsSpanningTree a b U → (∑ e ∈ T, c e) ≤ ∑ e ∈ U, c e

/-- Group sums from all minimum-cost spanning trees, choosing one weight per selected edge. -/
def minCostTreeSums [AddCommMonoid C] [LE C] [AddCommGroup G]
    (a b : E → V) (c : E → C) (W : E → Set G) : Set G :=
  {s | ∃ T : Finset E, IsMinCostSpanningTree a b c T ∧
    ∃ f : E → G, (∀ e ∈ T, f e ∈ W e) ∧ ∑ e ∈ T, f e = s}

private theorem rk_contract_add_rk [Finite E] {M : Matroid E} {P X : Set E}
    (hP : P ⊆ M.E) (hX : X ⊆ M.E) : rk (M ／ P) X + rk M P = rk M (X ∪ P) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis P hP
  obtain ⟨J, hJ, hIJ⟩ := hI.indep.subset_isBasis_of_subset
    (hI.subset.trans subset_union_right) (union_subset hX hP)
  have hinter := hI.inter_eq_of_subset_indep hIJ hJ.indep
  have hD : (M ／ P).IsBasis' (J \ P) X := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground, Matroid.contract_ground]
    have heq : X ∩ (M.E \ P) = (X ∪ P) \ P := by
      ext e
      have he := @hX e
      simp only [mem_inter_iff, mem_sdiff, mem_union]
      tauto
    rw [heq]
    exact hJ.contract_isBasis hI (by rw [← hinter, sdiff_union_inter]; exact hJ.indep)
  have hdiff : J \ P = J \ I := by rw [← hinter, inter_comm J P, sdiff_inter_self_eq_sdiff]
  simpa only [rk, hD.eRk_eq_encard, hI.eRk_eq_encard, hJ.eRk_eq_encard, ← Set.ncard_def, hdiff] using
    Set.ncard_sdiff_add_ncard_of_subset hIJ (Set.toFinite J)

/-- Within one cost layer, the rank on `X` counts the component mergers made by its edges. -/
theorem graphic_costLayerMinor_rk [Finite E] [Finite V] [LinearOrder C]
    (a b : E → V) (c : E → C) (t : C) (X : Set E) :
    let P : Set E := {e | c e < t}
    let Y : Set E := X ∩ {e | c e = t}
    rk (costLayerMinor (graphicMatroid a b) c t) X =
      incidenceComponentCount a b P - incidenceComponentCount a b (Y ∪ P) := by
  let M := graphicMatroid a b
  let P : Set E := {e | c e < t}
  let Y : Set E := X ∩ {e | c e = t}
  have hground : M.E = univ := graphicMatroid_ground a b
  have hP : costStrictPrefix M c t = P := by ext e; simp [costStrictPrefix, hground, P]
  have hR : {e ∈ M.E | c e = t} = {e | c e = t} := by ext e; simp [hground]
  have hsum : rk (M ／ P) Y + rk M P = rk M (Y ∪ P) :=
    rk_contract_add_rk (by rw [hground]; exact subset_univ _) (by rw [hground]; exact subset_univ _)
  have heq : rk (costLayerMinor M c t) X = rk (M ／ P) Y := by
    rw [costLayerMinor_eq_restrict, hP, hR, rk, Matroid.restrict_eRk_eq']
    rfl
  have hp := incidenceMatrix_rank_add_components ℚ a b P
  have hu := incidenceMatrix_rank_add_components ℚ a b (Y ∪ P)
  rw [← graphicMatroid_rk_eq_incidenceMatrix_rank] at hp hu
  change rk (costLayerMinor M c t) X = _
  rw [heq]
  change rk (M ／ P) Y = incidenceComponentCount a b P - incidenceComponentCount a b (Y ∪ P)
  change rk M P + incidenceComponentCount a b P = Nat.card V at hp
  change rk M (Y ∪ P) + incidenceComponentCount a b (Y ∪ P) = Nat.card V at hu
  omega

variable [Finite E] [Finite V] [Nonempty V] {a b : E → V} (hconn : IncidenceConnected a b univ)

include hconn

theorem isSpanningTree_iff_graphicMatroid_isBase (T : Finset E) :
    IsSpanningTree a b T ↔ (graphicMatroid a b).IsBase (T : Set E) := by
  simpa [IsSpanningTree] using (graphicMatroid_isBase_iff_spanningTree a b (T : Set E) hconn).symm

variable [AddCommGroup C] [LinearOrder C] (c : E → C)

theorem isMinCostSpanningTree_iff_isMinCostBase (T : Finset E) :
    IsMinCostSpanningTree a b c T ↔ IsMinCostBase (graphicMatroid a b) c T := by
  simp only [IsMinCostSpanningTree, IsMinCostBase, isSpanningTree_iff_graphicMatroid_isBase hconn]

theorem exists_minCostSpanningTree : ∃ T : Finset E, IsMinCostSpanningTree a b c T := by
  obtain ⟨T, hT⟩ := exists_minCostBase (graphicMatroid a b) c
  exact ⟨T, (isMinCostSpanningTree_iff_isMinCostBase hconn c T).2 hT⟩

variable [AddCommGroup G] (W : E → Set G)

theorem minCostTreeSums_eq_minCostSums :
    minCostTreeSums a b c W = minCostSums (graphicMatroid a b) c W := by
  ext s
  simp only [minCostTreeSums, minCostSums, mem_ofPred_eq,
    isMinCostSpanningTree_iff_isMinCostBase hconn c]

variable [IsOrderedAddMonoid C]

theorem minCostTreeSums_eq_sum_costLayers :
    minCostTreeSums a b c W = ∑ t ∈ costValues (graphicMatroid a b) c,
      sums (costLayerMinor (graphicMatroid a b) c t) W := by
  rw [minCostTreeSums_eq_minCostSums hconn, minCostSums_eq_sum_costLayers]

/-- The bound uses the stabilizer of the weights realized at minimum tree cost. -/
theorem minCostTreeSums_bound (hv : Valid W) (hf : ∀ e, (W e).Finite) :
    let S := minCostTreeSums a b c W
    let H := periods S
    Nat.card H * (1 + costGain (graphicMatroid a b) c W H) ≤ S.ncard := by
  rw [minCostTreeSums_eq_minCostSums hconn]
  exact (graphicMatroid_linearModel a b).optimum c hv hf

/-- The quotient thresholds over all proper subgroups guarantee full coverage at minimum cost. -/
theorem minCostTreeSums_eq_univ_of_forall_proper [Finite G] (hv : Valid W)
    (hm : ∀ L : AddSubgroup G, L ≠ ⊤ → Nat.card (G ⧸ L) ≤ 1 + costGain (graphicMatroid a b) c W L) :
    minCostTreeSums a b c W = univ := by
  rw [minCostTreeSums_eq_minCostSums hconn]
  exact ((graphicMatroid_linearModel a b).costBlocks c hv (fun _ => Set.toFinite _)).cover hv hm

/-- A target weight can be attained on a connected `|V| - 1` edge selection of minimum cost. -/
theorem exists_minCostSpanningTree_with_sum [Finite G] (hv : Valid W)
    (hm : ∀ L : AddSubgroup G, L ≠ ⊤ → Nat.card (G ⧸ L) ≤ 1 + costGain (graphicMatroid a b) c W L)
    (s : G) :
    ∃ T : Finset E, IsMinCostSpanningTree a b c T ∧
      ∃ f : E → G, (∀ e ∈ T, f e ∈ W e) ∧ ∑ e ∈ T, f e = s := by
  change s ∈ minCostTreeSums a b c W
  rw [minCostTreeSums_eq_univ_of_forall_proper hconn c W hv hm]
  exact mem_univ s

/-- A missing target gives a proper subgroup for which the quotient threshold fails. -/
theorem exists_proper_subgroup_of_missing_minCostTreeSum [Finite G] (hv : Valid W) {s : G}
    (hs : s ∉ minCostTreeSums a b c W) :
    ∃ L : AddSubgroup G, L ≠ ⊤ ∧ 1 + costGain (graphicMatroid a b) c W L < Nat.card (G ⧸ L) := by
  by_contra! h
  apply hs
  rw [minCostTreeSums_eq_univ_of_forall_proper hconn c W hv h]
  exact mem_univ s

omit W in
/-- With one fixed weight on each edge, the threshold yields a minimum-cost tree with that sum. -/
theorem exists_minCostSpanningTree_with_weight [Finite G] (w : E → G)
    (hm : ∀ L : AddSubgroup G, L ≠ ⊤ →
      Nat.card (G ⧸ L) ≤ 1 + costGain (graphicMatroid a b) c (fun e => {w e}) L) (s : G) :
    ∃ T : Finset E, IsMinCostSpanningTree a b c T ∧ ∑ e ∈ T, w e = s := by
  obtain ⟨T, hT, f, hf, hsum⟩ := exists_minCostSpanningTree_with_sum hconn c (fun e => {w e})
    (fun e => singleton_nonempty (w e)) hm s
  refine ⟨T, hT, ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun e he => (show f e = w e from hf e he).symm

end SS3
