import Wild.AllFields
import Weights.Theorems
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Ring

namespace Journal.Weights

open Set
open scoped BigOperators

variable {K E J G : Type*} [Field K] [Finite J] [AddCommGroup G]

abbrev columnSpan (v : E → J → K) := Submodule.span K (range v)

noncomputable def columnRank (v : E → J → K) := Module.finrank K (columnSpan v)

def columnInSpan (v : E → J → K) (e : E) : columnSpan v :=
  ⟨v e, Submodule.subset_span (mem_range_self e)⟩

/-- Coordinates of the columns in a basis of their actual span. Dependent rows
    and zero columns are allowed in the input. -/
noncomputable def normalizedColumns (v : E → J → K) : E → Fin (columnRank v) → K :=
  fun e => (Module.finBasis K (columnSpan v)).equivFun (columnInSpan v e)

theorem normalizedColumns_basis_iff (v : E → J → K) (b : Fin (columnRank v) → E) :
    IsColumnBasis (normalizedColumns v) b ↔ LinearIndependent K (v ∘ b) := by
  let equiv := (Module.finBasis K (columnSpan v)).equivFun
  have he : LinearIndependent K (normalizedColumns v ∘ b) ↔
      LinearIndependent K (columnInSpan v ∘ b) := by
    constructor
    · intro h
      exact h.of_comp equiv.toLinearMap
    · intro h
      exact h.map' equiv.toLinearMap equiv.ker
  have hs : LinearIndependent K (columnInSpan v ∘ b) ↔ LinearIndependent K (v ∘ b) := by
    constructor
    · intro h
      exact h.map' (columnSpan v).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    · intro h
      exact h.of_comp (columnSpan v).subtype
  exact (Matrix.nonsingular_iff_det_ne_zero.symm.trans Matrix.linearIndependent_col_iff.symm).trans
    (he.trans hs)

/-- Every finite column family has an ordered basis of its actual rank, with no
    full-rank assumption on the input matrix. -/
theorem normalizedColumns_basis_exists [Finite E] (v : E → J → K) :
    ∃ b, IsColumnBasis (normalizedColumns v) b := by
  classical
  obtain ⟨T, a, hainj, hspan, hi⟩ := exists_linearIndependent' (K := K) v
  let : Finite T := Finite.of_injective a hainj
  let : Fintype T := Fintype.ofFinite T
  have hc : Fintype.card T = columnRank v := by
    rw [← finrank_span_eq_card hi, hspan]
    rfl
  let eq : Fin (columnRank v) ≃ T := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨a ∘ eq, (normalizedColumns_basis_iff v _).mpr (hi.comp eq eq.injective)⟩

theorem normalizedColumns_ne_zero_iff (v : E → J → K) (e : E) :
    normalizedColumns v e ≠ 0 ↔ v e ≠ 0 := by
  let f := (Module.finBasis K (columnSpan v)).equivFun
  change f (columnInSpan v e) ≠ 0 ↔ v e ≠ 0
  exact not_congr ((map_eq_zero_iff f f.injective).trans Subtype.ext_iff)

/-- Ranks of arbitrary column subsets are invariant under passing to the actual
    column span and using its coordinates. -/
theorem normalizedColumns_finrank (v : E → J → K) (s : Set E) :
    Module.finrank K (Submodule.span K (normalizedColumns v '' s)) =
      Module.finrank K (Submodule.span K (v '' s)) := by
  let S := Submodule.span K (columnInSpan v '' s)
  let e := (Module.finBasis K (columnSpan v)).equivFun
  have he : S.map e.toLinearMap = Submodule.span K (normalizedColumns v '' s) := by
    dsimp only [S]
    rw [Submodule.map_span, Set.image_image]
    rfl
  have hm : S.map (columnSpan v).subtype = Submodule.span K (v '' s) := by
    dsimp only [S]
    rw [Submodule.map_span, Set.image_image]
    rfl
  exact (he ▸ e.finrank_map_eq S).trans
    (hm ▸ (Submodule.equivMapOfInjective (columnSpan v).subtype Subtype.val_injective S).finrank_eq)

/-- Native basis sums of an arbitrary matrix, using independent tuples of
    length equal to the dimension of its column span. -/
noncomputable def matrixBasisSums (v : E → J → K) (W : E → Set G) : Set G :=
  Set.ofPred (ChoiceValues (fun b : Fin (columnRank v) → E => LinearIndependent K (v ∘ b))
    (fun e g => g ∈ W e) (fun g => ∑ i, g i))

theorem matrixBasisSums_eq (v : E → J → K) (W : E → Set G) :
    matrixBasisSums v W = basisSums (normalizedColumns v) W := by
  ext g
  constructor
  · rintro ⟨b, hb, u, hu, hg⟩
    exact ⟨b, (normalizedColumns_basis_iff v b).mpr hb, u, hu, hg⟩
  · rintro ⟨b, hb, u, hu, hg⟩
    exact ⟨b, (normalizedColumns_basis_iff v b).mp hb, u, hu, hg⟩

noncomputable def matrixFibreRankSum (v : E → J → K) (W : E → Set G) : ℕ :=
  ∑ᶠ g, Module.finrank K (Submodule.span K (v '' {e | g ∈ W e}))

omit [Finite J] [AddCommGroup G] in
theorem matrixFibreRankSum_eq_finite_sum [Finite E] (v : E → J → K) (W : E → Set G)
    (hfin : ∀ e, (W e).Finite) :
    matrixFibreRankSum v W = ∑ g ∈ (Set.finite_iUnion hfin).toFinset,
      Module.finrank K (Submodule.span K (v '' {e | g ∈ W e})) := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro g hg
  by_contra hnot
  apply hg
  have he : {e | g ∈ W e} = (∅ : Set E) := Set.eq_empty_iff_forall_notMem.mpr fun e he =>
    hnot ((Set.Finite.mem_toFinset _).mpr (Set.mem_iUnion.mpr ⟨e, he⟩))
  have hz : Module.finrank K (Submodule.span K (v '' (∅ : Set E))) = 0 := by
    rw [Set.image_empty, Submodule.span_empty]
    exact finrank_bot K (J → K)
  exact (congrArg (fun s : Set E => Module.finrank K (Submodule.span K (v '' s))) he).trans hz

omit [AddCommGroup G] in
theorem matrixFibreRankSum_eq (v : E → J → K) (W : E → Set G) :
    matrixFibreRankSum v W = fibreRankSum (normalizedColumns v) W :=
  finsum_congr fun g => (normalizedColumns_finrank v {e | g ∈ W e}).symm

noncomputable def matrixWeightBound (v : E → J → K) (W : E → Set G) : Prop :=
  let S := matrixBasisSums v W
  let H := periods S
  Nat.card H * (1 + matrixFibreRankSum v (projectedLists (periodQuotient S) W)) ≤
    S.ncard + Nat.card H * columnRank v

noncomputable def matrixTame (p : ℕ) (v : E → J → K) (W : E → Set G) : Prop :=
  let q := periodQuotient (matrixBasisSums v W)
  NoNTorsion p (differenceGroup {g | ∃ e, v e ≠ 0 ∧ g ∈ q '' W e})

theorem matrixWeightBound_eq (v : E → J → K) (W : E → Set G) :
    matrixWeightBound v W = BasisWeightBound (normalizedColumns v) W := by
  dsimp only [matrixWeightBound, BasisWeightBound]
  rw [matrixBasisSums_eq, matrixFibreRankSum_eq]

theorem matrixTame_eq (p : ℕ) (v : E → J → K) (W : E → Set G) :
    matrixTame p v W = TameAfterQuotient p (normalizedColumns v) W := by
  let pred (S : Set G) := NoNTorsion p
    (differenceGroup {g | ∃ e, v e ≠ 0 ∧ g ∈ periodQuotient S '' W e})
  have h := congrArg pred (matrixBasisSums_eq v W)
  refine h.trans ?_
  let S := basisSums (normalizedColumns v) W
  apply congrArg (fun P : Set (G ⧸ periods S) => NoNTorsion p (differenceGroup P))
  ext g
  change (∃ e, v e ≠ 0 ∧ g ∈ periodQuotient S '' W e) ↔
    (∃ e, normalizedColumns v e ≠ 0 ∧ g ∈ periodQuotient S '' W e)
  simp only [normalizedColumns_ne_zero_iff]

omit [Finite J] in
/-- The manuscript's integer formula, in the original order of its terms. -/
theorem matrixWeightBound_iff (v : E → J → K) (W : E → Set G) :
    matrixWeightBound v W ↔
      let S := matrixBasisSums v W
      let H := periods S
      (Nat.card H : ℤ) * (1 - (columnRank v : ℤ) +
        (matrixFibreRankSum v (projectedLists (periodQuotient S) W) : ℤ)) ≤ (S.ncard : ℤ) := by
  dsimp only [matrixWeightBound]
  let S := matrixBasisSums v W
  let a := Nat.card (periods S)
  let n := matrixFibreRankSum v (projectedLists (periodQuotient S) W)
  let r := columnRank v
  change a * (1 + n) ≤ S.ncard + a * r ↔
    (a : ℤ) * (1 - (r : ℤ) + (n : ℤ)) ≤ (S.ncard : ℤ)
  have h : (a : ℤ) * (1 - (r : ℤ) + (n : ℤ)) = (a : ℤ) * (1 + (n : ℤ)) - (a : ℤ) * (r : ℤ) := by
    ring
  rw [h, sub_le_iff_le_add]
  exact_mod_cast (Iff.rfl : a * (1 + n) ≤ S.ncard + a * r ↔ a * (1 + n) ≤ S.ncard + a * r)

/-- The all-fields theorem directly on an arbitrary finite matrix. -/
theorem schrijverSeymour_matrix_all_fields [Finite E] (A : Matrix J E K)
    (W : E → Set G) (hfin : ∀ e, (W e).Finite) (hne : ∀ e, (W e).Nonempty) :
    matrixWeightBound A.col W := by
  rw [matrixWeightBound_eq]
  exact schrijverSeymour_all_fields _ _ (normalizedColumns_basis_exists _) hfin hne

/-- The characteristic-zero theorem directly on an arbitrary finite matrix. -/
theorem schrijverSeymour_matrix_charZero [Finite E] [CharZero K] (A : Matrix J E K)
    (W : E → Set G) (hfin : ∀ e, (W e).Finite) (hne : ∀ e, (W e).Nonempty) :
    matrixWeightBound A.col W := by
  rw [matrixWeightBound_eq]
  exact schrijverSeymour_charZero _ _ (normalizedColumns_basis_exists _) hfin hne

/-- The tame positive-characteristic theorem directly on an arbitrary finite matrix. -/
theorem schrijverSeymour_matrix_tame_charP [Finite E] {p : ℕ} (hp : 0 < p) [CharP K p]
    (A : Matrix J E K) (W : E → Set G) (hfin : ∀ e, (W e).Finite)
    (hne : ∀ e, (W e).Nonempty) (ht : 0 < columnRank A.col → matrixTame p A.col W) :
    matrixWeightBound A.col W := by
  rw [matrixWeightBound_eq]
  have hprime := (CharP.char_is_prime_or_zero K p).resolve_right hp.ne'
  refine schrijverSeymour_tame_charP hprime _ _ (normalizedColumns_basis_exists _) hfin hne ?_
  intro hr
  exact (matrixTame_eq p A.col W).mp (ht hr)

end Journal.Weights

#print axioms Journal.Weights.normalizedColumns_basis_exists
#print axioms Journal.Weights.normalizedColumns_finrank
#print axioms Journal.Weights.matrixFibreRankSum_eq_finite_sum
#print axioms Journal.Weights.matrixWeightBound_iff
#print axioms Journal.Weights.schrijverSeymour_matrix_charZero
#print axioms Journal.Weights.schrijverSeymour_matrix_tame_charP

#print axioms Journal.Weights.schrijverSeymour_matrix_all_fields
