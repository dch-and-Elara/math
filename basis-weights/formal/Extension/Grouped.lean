import Extension.Transversal
import SS3.Theorem

open Set
open scoped BigOperators

namespace SS3

variable {E ι : Type*} [Finite E] [Fintype ι]

/-- Count vectors satisfying the total rank and all group rank inequalities. -/
def groupedFeasible (M : Matroid E) (c : E → ι) : Set (ι → ℕ) :=
  {a | (∑ i, a i) = rank M ∧
    ∀ J : Finset ι, (∑ i ∈ J, a i) ≤ rk M (c ⁻¹' (J : Set ι))}

/-- Every vector satisfying the group rank inequalities is attained by a basis. -/
theorem exists_isBase_of_mem_groupedFeasible [DecidableEq ι] {M : Matroid E}
    {c : E → ι} {a : ι → ℕ} (ha : a ∈ groupedFeasible M c) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ ∀ i, (B.filter fun e => c e = i).card = a i := by
  classical
  obtain ⟨htotal, hrank⟩ := ha
  let A (j : Σ i : ι, Fin (a i)) : Set E := {e | c e = j.1}
  have hall (S : Finset (Σ i : ι, Fin (a i))) : S.card ≤ rk M (⋃ j ∈ S, A j) := by
    let J := S.image Sigma.fst
    have hsub : S ⊆ J.sigma (fun i => (Finset.univ : Finset (Fin (a i)))) := by
      intro j hj
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hj, Finset.mem_univ _⟩
    have hcard : S.card ≤ ∑ i ∈ J, a i := by
      simpa only [Finset.card_sigma, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card hsub
    have hUnion : (⋃ j ∈ S, A j) = c ⁻¹' (J : Set ι) := by
      ext x
      simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe,
        J, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩, fun ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩⟩
    rw [hUnion]
    exact hcard.trans (hrank J)
  obtain ⟨e, he, hindep, hmem⟩ := exists_independent_representatives M A hall
  let emb : (Σ i : ι, Fin (a i)) ↪ E := ⟨e, he⟩
  let B := Finset.univ.map emb
  have hBset : (B : Set E) = Set.range e := by
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
    rfl
  have hBcard : B.card = rank M := by
    simpa only [B, Finset.card_map, Finset.card_univ, Fintype.card_sigma,
      Fintype.card_fin] using htotal
  have hI : M.Indep (B : Set E) := hBset ▸ hindep
  have hB : M.IsBase (B : Set E) := by
    apply hI.isBase_of_eRk_ge (Set.toFinite _)
    rw [hI.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hBcard, rank,
      ENat.natCast_toNat ((M.eRank_ne_top_iff).mpr inferInstance)]
  refine ⟨B, hB, fun i => ?_⟩
  have hlabel (j : Σ i : ι, Fin (a i)) : c (emb j) = j.1 := hmem j
  have hfilter :
      (Finset.univ : Finset (Σ i : ι, Fin (a i))).filter ((fun x => c x = i) ∘ emb) =
        ({i} : Finset ι).sigma (fun j => (Finset.univ : Finset (Fin (a j)))) := by
    ext j
    simp [Finset.mem_sigma, hlabel]
  rw [show B = Finset.univ.map emb from rfl, Finset.filter_map, hfilter, Finset.card_map]
  simp

omit [Finite E] in
/-- A basis supplies a feasible count vector for every grouping of its elements. -/
theorem mem_groupedFeasible_of_isBase [DecidableEq ι] {M : Matroid E} (c : E → ι)
    {B : Finset E} (hB : M.IsBase (B : Set E)) :
    (fun i => (B.filter fun e => c e = i).card) ∈ groupedFeasible M c := by
  have hBcard : B.card = rank M := by
    simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast, rank] using
      congrArg ENat.toNat hB.encard_eq_eRank
  refine ⟨(Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ => Finset.mem_univ _)).symm.trans hBcard,
    fun J => ?_⟩
  rw [Finset.sum_card_fiberwise_eq_card_filter B J c]
  let F := B.filter (fun e => c e ∈ J)
  have hF : M.Indep (F : Set E) := hB.indep.subset (Finset.filter_subset _ _)
  have hsub : (F : Set E) ⊆ c ⁻¹' (J : Set ι) :=
    fun _ he => (Finset.mem_filter.mp he).2
  have hle := M.eRk_mono hsub
  rw [hF.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard] at hle
  have hfin : M.eRk (c ⁻¹' (J : Set ι)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hB.encard_eq_eRank ▸ B.finite_toSet.encard_lt_top.ne) (M.eRk_le_eRank _)
  simpa only [rk, ENat.toNat_natCast] using ENat.toNat_le_toNat hle hfin

/-- The complete set of basis count vectors is given by the group rank inequalities. -/
theorem groupedFeasible_iff_exists_isBase [DecidableEq ι] (M : Matroid E)
    (c : E → ι) (a : ι → ℕ) :
    a ∈ groupedFeasible M c ↔
      ∃ B : Finset E, M.IsBase (B : Set E) ∧ ∀ i, (B.filter fun e => c e = i).card = a i := by
  refine ⟨exists_isBase_of_mem_groupedFeasible, ?_⟩
  rintro ⟨B, hB, hcounts⟩
  simpa only [funext hcounts] using mem_groupedFeasible_of_isBase c hB

omit [Finite E] in
private theorem sum_grouped_counts {G : Type*} [AddCommGroup G] [DecidableEq ι]
    (B : Finset E) (c : E → ι) (w : ι → G) :
    (∑ i, (B.filter fun e => c e = i).card • w i) = ∑ e ∈ B, w (c e) := by
  simpa only [Finset.sum_const] using Finset.sum_fiberwise' B c w

/-- The weighted image of the full feasible count set is the basis sumset. -/
theorem groupedFeasible_image_eq_basisSums {G : Type*} [AddCommGroup G]
    (M : Matroid E) (c : E → ι) (w : ι → G) :
    (fun a : ι → ℕ => ∑ i, a i • w i) '' groupedFeasible M c = basisSums M (w ∘ c) := by
  classical
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨B, hB, hcounts⟩ := exists_isBase_of_mem_groupedFeasible ha
    refine ⟨B, hB, ?_⟩
    change (∑ e ∈ B, w (c e)) = _
    simpa only [hcounts] using (sum_grouped_counts B c w).symm
  · rintro ⟨B, hB, rfl⟩
    exact ⟨_, mem_groupedFeasible_of_isBase c hB, sum_grouped_counts B c w⟩

end SS3
