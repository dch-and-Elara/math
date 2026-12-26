import Weights.WeightedSpace
import Determinant.Stabilizer

namespace Journal.Weights

open Journal.Determinant
open scoped BigOperators

variable {K E G I : Type*} [Field K] [AddCommGroup G] {r : ℕ}

/-- Directly expanding finite linear combinations in each row gives the same
determinant span using only the generators. The indexing type may be infinite. -/
private theorem detSpace_span_generators (x : E → SplitVector K I r) :
    detSpace (Submodule.span K (Set.range x)) =
      Submodule.span K (Set.range fun b : Fin r → E => detValue fun i => x (b i)) := by
  classical
  let D := Submodule.span K (Set.range fun b : Fin r → E => detValue fun i => x (b i))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    have hu (i : Fin r) := (u i).property
    simp only [← Finsupp.range_linearCombination, LinearMap.mem_range,
      Finsupp.linearCombination_apply, Finsupp.sum] at hu
    choose c hc using hu
    let det :=
      (Matrix.detRowAlternating (n := Fin r) (R := I → K)).toMultilinearMap.restrictScalars K
    change det (fun i => (u i).val) ∈ D
    rw [show (fun i => (u i).val) = fun i => ∑ j ∈ (c i).support, c i j • x j from
      funext fun i => (hc i).symm, det.map_sum_finset]
    refine D.sum_mem fun b _ => ?_
    rw [det.map_smul_univ]
    exact D.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨fun i => ⟨x (b i), Submodule.subset_span ⟨b i, rfl⟩⟩, rfl⟩

/-- Under any splitting, the determinant space is the transported span of the
group symbols for the single basis sums. -/
theorem detSpace_splitWeightedSpace (φ : WeightAlgebra K G ≃ₐ[K] (I → K))
    (v : E → Fin r → K) (w : E → G) :
    detSpace (splitWeightedSpace φ v w) =
      (AddMonoidAlgebra.supported K K (singleBasisSums v w)).map φ.toLinearEquiv.toLinearMap := by
  rw [splitWeightedSpace, weightedSpace, Submodule.map_span, ← Set.range_comp,
    detSpace_span_generators, ← span_generator_determinants, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span K)
  apply congrArg Set.range
  funext b
  exact (φ.map_det (Matrix.of fun i j => weightedColumn v w (b i) j)).symm

/-- The transported determinant space has dimension equal to the number of basis sums. -/
theorem finrank_detSpace_splitWeightedSpace [Finite E] (φ : WeightAlgebra K G ≃ₐ[K] (I → K))
    (v : E → Fin r → K) (w : E → G) :
    Module.finrank K (detSpace (splitWeightedSpace φ v w)) = (singleBasisSums v w).ncard := by
  rw [detSpace_splitWeightedSpace, LinearEquiv.finrank_map_eq]
  exact finrank_supported _ (singleBasisSums_finite v w)

/-- Aperiodicity of the basis sums gives the scalar stabilizer required by the
split determinant-space theorem. -/
theorem scalar_stabilizer_splitWeightedSpace [Finite E] (φ : WeightAlgebra K G ≃ₐ[K] (I → K))
    (v : E → Fin r → K) (w : E → G) (haper : Aperiodic (singleBasisSums v w)) :
    ∀ a ∈ stabilizer (detSpace (splitWeightedSpace φ v w)), ∃ k : K, a = fun _ => k := by
  intro a ha
  rw [detSpace_splitWeightedSpace, mem_stabilizer] at ha
  let D := AddMonoidAlgebra.supported K K (singleBasisSums v w)
  have hmul : ∀ d ∈ D, φ.symm a * d ∈ D := by
    intro d hd
    have h := ha (φ d) (Submodule.mem_map_of_mem (f := φ.toLinearEquiv.toLinearMap) hd)
    have hpre := (Submodule.mem_map_equiv D).mp h
    change φ.symm (a * φ d) ∈ D at hpre
    simpa only [map_mul, AlgEquiv.symm_apply_apply] using hpre
  obtain ⟨k, hk⟩ :=
    (supported_multiplier_scalar (singleBasisSums_finite v w) haper (φ.symm a)).mp hmul
  refine ⟨k, ?_⟩
  calc
    a = φ (φ.symm a) := (φ.apply_symm_apply a).symm
    _ = φ (algebraMap K (WeightAlgebra K G) k) := congrArg φ hk
    _ = fun _ => k := φ.commutes k

#print axioms detSpace_splitWeightedSpace
#print axioms finrank_detSpace_splitWeightedSpace
#print axioms scalar_stabilizer_splitWeightedSpace

end Journal.Weights
