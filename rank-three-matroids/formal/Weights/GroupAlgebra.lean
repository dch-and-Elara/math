import Weights.Represented
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace Journal.Weights

open Set
open scoped BigOperators

variable {K E G : Type*} [Field K] [AddCommGroup G] {r : ℕ}

abbrev WeightAlgebra (K G : Type*) [Field K] [AddCommGroup G] := AddMonoidAlgebra K G

noncomputable def weightSymbol (K : Type*) [Field K] (g : G) : WeightAlgebra K G :=
  AddMonoidAlgebra.single g 1

theorem prod_weightSymbol {I : Type*} (s : Finset I) (w : I → G) :
    (∏ i ∈ s, weightSymbol K (w i)) = weightSymbol K (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightSymbol, AddMonoidAlgebra.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    simp [weightSymbol]

/-- The column representing `e`, with its entries carried by the group symbol of `w e`. -/
noncomputable def weightedColumn (v : E → Fin r → K) (w : E → G) (e : E) : Fin r → WeightAlgebra K G :=
  fun i => weightSymbol K (w e) * algebraMap K (WeightAlgebra K G) (v e i)

/-- The basis-weight coefficients of the determinant of any tuple of generating columns. -/
theorem det_weightedColumns (v : E → Fin r → K) (w : E → G) (b : Fin r → E) :
    (Matrix.of fun i j => weightedColumn v w (b i) j).det =
      (basisMatrix v b).det • weightSymbol K (∑ i, w (b i)) := by
  change (Matrix.of fun i j => weightSymbol K (w (b i)) *
    ((basisMatrix v b).transpose.map (algebraMap K (WeightAlgebra K G))) i j).det = _
  rw [Matrix.det_mul_column, prod_weightSymbol]
  change weightSymbol K (∑ i, w (b i)) *
    ((algebraMap K (WeightAlgebra K G)).mapMatrix (basisMatrix v b).transpose).det = _
  rw [← RingHom.map_det, Matrix.det_transpose]
  rw [Algebra.smul_def, mul_comm]

/-- A nonzero coefficient of a multiplier preserving a supported subspace gives
    an additive period of its support set. -/
theorem period_of_supported_multiplier {T : Set G} (hT : T.Finite)
    {a : WeightAlgebra K G} (ha : ∀ d ∈ AddMonoidAlgebra.supported K K T,
      a * d ∈ AddMonoidAlgebra.supported K K T) {g : G} (hg : a.coeff g ≠ 0) :
    g ∈ periods T := by
  apply mem_periods_of_translate_subset hT
  intro t ht
  have hd : weightSymbol K t ∈ AddMonoidAlgebra.supported K K T := by
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  by_contra hnot
  have hz := (AddMonoidAlgebra.mem_supported'.mp (ha _ hd)) (t + g) hnot
  rw [add_comm t g] at hz
  simp only [weightSymbol, AddMonoidAlgebra.coeff_mul_single_add, mul_one] at hz
  exact hg hz

/-- For an aperiodic finite sum set the entire multiplier algebra is scalar. -/
theorem supported_multiplier_scalar {T : Set G} (hT : T.Finite) (haper : Aperiodic T)
    (a : WeightAlgebra K G) :
    (∀ d ∈ AddMonoidAlgebra.supported K K T, a * d ∈ AddMonoidAlgebra.supported K K T) ↔
      ∃ k : K, a = algebraMap K (WeightAlgebra K G) k := by
  constructor
  · intro ha
    refine ⟨a.coeff 0, ?_⟩
    ext g
    by_cases h : g = 0
    · subst g
      simp
    · have hz : a.coeff g = 0 := by
        by_contra hn
        exact h (haper g (period_of_supported_multiplier hT ha hn))
      simp [hz, h]
  · rintro ⟨k, rfl⟩ d hd
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hd

omit [AddCommGroup G] in
theorem finrank_supported (T : Set G) (hT : T.Finite) :
    Module.finrank K (AddMonoidAlgebra.supported K K T) = T.ncard := by
  classical
  let := hT.fintype
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) T).finrank_eq,
    Module.finrank_finsupp_self, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- The span of the determinants on the generators already equals the span of
    all basis-weight symbols. This step both permits repeated labels and excludes
    tuples whose underlying columns are dependent. -/
theorem span_generator_determinants (v : E → Fin r → K) (w : E → G) :
    Submodule.span K (range fun b : Fin r → E =>
        (Matrix.of fun i j => weightedColumn v w (b i) j).det) =
      AddMonoidAlgebra.supported K K (singleBasisSums v w) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change (Matrix.of fun i j => weightedColumn v w (b i) j).det ∈ _
    rw [det_weightedColumns]
    by_cases hb : IsColumnBasis v b
    · apply Submodule.smul_mem
      rw [AddMonoidAlgebra.supported_eq_span_single]
      exact Submodule.subset_span ⟨∑ i, w (b i), ⟨b, hb, rfl⟩, rfl⟩
    · change ¬ (basisMatrix v b).det ≠ 0 at hb
      rw [not_not.mp hb, zero_smul]
      exact Submodule.zero_mem _
  · rw [AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, ⟨b, hb, hs⟩, rfl⟩
    let P := Submodule.span K (range fun b : Fin r → E =>
      (Matrix.of fun i j => weightedColumn v w (b i) j).det)
    have hdet : (basisMatrix v b).det • weightSymbol K (∑ i, w (b i)) ∈ P :=
      det_weightedColumns v w b ▸ Submodule.subset_span (mem_range_self b)
    have hi := P.smul_mem ((basisMatrix v b).det⁻¹) hdet
    change (∑ i, w (b i)) = s at hs
    change weightSymbol K s ∈ P
    simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul, hs] using hi

end Journal.Weights

#print axioms Journal.Weights.det_weightedColumns
#print axioms Journal.Weights.supported_multiplier_scalar
#print axioms Journal.Weights.finrank_supported
#print axioms Journal.Weights.span_generator_determinants
