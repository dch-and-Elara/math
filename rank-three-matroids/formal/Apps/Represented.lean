import SS3.Defs
import Weights.Theorems

open Set Journal.Weights
open scoped BigOperators

namespace SS3

variable {E G K : Type*} [Field K] {r : ℕ}

/-- A full-rank column realization of an abstract matroid. The rank identity
is stated for all ambient subsets, including those containing elements outside
the matroid ground set. -/
structure ColumnRealization (M : Matroid E) (v : E → Fin r → K) : Prop where
  rank_eq : rank M = r
  isColumnBasis_iff : ∀ b : Fin r → E,
    IsColumnBasis v b ↔ Function.Injective b ∧ M.IsBase (Set.range b)
  finrank_span_eq : ∀ X : Set E, Module.finrank K (Submodule.span K (v '' X)) = rk M X

private theorem coe_univ_map_eq_range (b : Fin r ↪ E) :
    ((Finset.univ.map b : Finset E) : Set E) = Set.range b := by
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]

private theorem exists_indexed_base {M : Matroid E} {v : E → Fin r → K}
    (h : ColumnRealization M v) {B : Finset E} (hB : M.IsBase (B : Set E)) :
    ∃ b : Fin r ↪ E, Finset.univ.map b = B ∧ IsColumnBasis v b := by
  have hcard : B.card = r := by
    have he := congrArg ENat.toNat hB.encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at he
    exact he.trans h.rank_eq
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let b : Fin r ↪ E := e.toEmbedding.trans (Function.Embedding.subtype (fun x => x ∈ B))
  have hRange : Set.range b = (B : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨b, Finset.coe_injective ((coe_univ_map_eq_range b).trans hRange), ?_⟩
  exact (h.isColumnBasis_iff b).mpr ⟨b.injective, hRange.symm ▸ hB⟩

variable [AddCommGroup G]

/-- Ordered column bases and finite matroid bases give the same sums of
choices from the lists. -/
theorem ColumnRealization.basisSums_eq {M : Matroid E} {v : E → Fin r → K}
    (h : ColumnRealization M v) (W : E → Set G) :
    Journal.Weights.basisSums v W = sums M W := by
  classical
  ext s
  constructor
  · rintro ⟨b, hb, u, hu, hsum⟩
    let emb : Fin r ↪ E := ⟨b, hb.injective⟩
    let B : Finset E := Finset.univ.map emb
    have hB : M.IsBase (B : Set E) := by
      rw [coe_univ_map_eq_range emb]
      exact ((h.isColumnBasis_iff b).mp hb).2
    let f (e : E) : G := if he : e ∈ Set.range b then u he.choose else 0
    have hf (i : Fin r) : f (b i) = u i := by
      have he := Set.mem_range_self (f := b) i
      unfold f
      rw [dite_eq_left he]
      exact congrArg u (hb.injective he.choose_spec)
    refine ⟨B, hB, f, ?_, ?_⟩
    · intro e he
      have hmem : e ∈ Set.range b := (coe_univ_map_eq_range emb) ▸ he
      obtain ⟨i, rfl⟩ := hmem
      rw [hf i]
      exact hu i
    · change (∑ e ∈ Finset.univ.map emb, f e) = s
      rw [Finset.sum_map]
      exact (Finset.sum_congr rfl fun i _ => hf i).trans hsum
  · rintro ⟨B, hB, f, hf, hsum⟩
    obtain ⟨b, hmap, hb⟩ := exists_indexed_base h hB
    refine ⟨b, hb, f ∘ b, fun i => ?_, ?_⟩
    · exact hf (b i) (hmap ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · change (∑ i : Fin r, f (b i)) = s
      rwa [← Finset.sum_map, hmap]

omit [AddCommGroup G] in
theorem ColumnRealization.fibreRankSum_eq_mass {M : Matroid E} {v : E → Fin r → K}
    (h : ColumnRealization M v) (W : E → Set G) :
    fibreRankSum v W = mass M W :=
  finsum_congr fun g => h.finrank_span_eq (fibre W g)

/-- The matrix inequality transfers along the realization, including its
period subgroup and all ranks in the period quotient. -/
theorem ColumnRealization.basisWeightBound_iff {M : Matroid E} {v : E → Fin r → K}
    (h : ColumnRealization M v) (W : E → Set G) :
    BasisWeightBound v W ↔ Bound M W := by
  dsimp only [BasisWeightBound, quotientLists, sumQuotient, Bound]
  rw [h.basisSums_eq W, h.fibreRankSum_eq_mass, h.rank_eq]
  rfl

/-- The characteristic-zero bound for an abstract matroid with an explicit
column realization. Only the individual weight lists need be finite. -/
theorem ColumnRealization.bound_charZero [Finite E] [CharZero K]
    {M : Matroid E} {v : E → Fin r → K} (h : ColumnRealization M v)
    (W : E → Set G) (hfin : ∀ e, (W e).Finite) (hv : Valid W) : Bound M W := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  let Bfin := (Set.toFinite B).toFinset
  have hBfin : M.IsBase (Bfin : Set E) := by simpa only [Bfin, Set.Finite.coe_toFinset] using hB
  obtain ⟨b, _, hb⟩ := exists_indexed_base h hBfin
  exact (h.basisWeightBound_iff W).mp
    (schrijverSeymour_charZero v W ⟨b, hb⟩ hfin hv)

/-- Finite weight groups supply the list finiteness required by the
characteristic-zero bound. -/
theorem bound_of_charZero_representation [Finite E] [Finite G] [CharZero K]
    {M : Matroid E} {v : E → Fin r → K} (h : ColumnRealization M v)
    (W : E → Set G) (hv : Valid W) : Bound M W :=
  h.bound_charZero W (fun _ => Set.toFinite _) hv

/-- A represented component also satisfies the bound after any common
projection of the weights, as needed in a direct-sum argument. -/
theorem ColumnRealization.bound_project [Finite E] [CharZero K]
    {Q : Type*} [AddCommGroup Q] {M : Matroid E} {v : E → Fin r → K}
    (h : ColumnRealization M v) (W : E → Set G) (q : G →+ Q)
    (hfin : ∀ e, (W e).Finite) (hv : Valid W) : Bound M (project q W) :=
  h.bound_charZero _ (fun e => (hfin e).image q) (fun e => (hv e).image q)

end SS3
