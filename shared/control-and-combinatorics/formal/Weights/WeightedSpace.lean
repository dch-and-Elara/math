import Weights.GroupAlgebra
import Determinant.Space
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace Journal.Weights

open Set
open scoped BigOperators

variable {K E G I : Type*} [Field K] [AddCommGroup G] {r : ℕ}

noncomputable def weightedSpace (v : E → Fin r → K) (w : E → G) :
    Submodule K (Fin r → WeightAlgebra K G) :=
  Submodule.span K (range (weightedColumn v w))

noncomputable def coefficientColumns : (Fin r → WeightAlgebra K G) →ₗ[K] (G → Fin r → K) where
  toFun x g i := (x i).coeff g
  map_add' x y := by rfl
  map_smul' c x := by rfl

theorem coefficientColumns_injective : Function.Injective (coefficientColumns (K := K) (G := G) (r := r)) := by
  intro a b hab
  funext i
  ext g
  exact congrFun (congrFun hab g) i

theorem coefficientColumns_weighted [DecidableEq G] (v : E → Fin r → K) (w : E → G) (e : E) :
    coefficientColumns (weightedColumn v w e) = Pi.single (w e) (v e) := by
  funext g i
  change (weightSymbol K (w e) * algebraMap K (WeightAlgebra K G) (v e i)).coeff g = _
  rw [mul_comm, ← Algebra.smul_def]
  by_cases h : g = w e
  · subst g
    simp [weightSymbol]
  · simp [weightSymbol, h, Pi.single_eq_of_ne]

noncomputable def fibreSpace (v : E → Fin r → K) (w : E → G) (g : G) :
    Submodule K (Fin r → K) := Submodule.span K (v '' {e | g = w e})

theorem map_weightedSpace [Fintype G] (v : E → Fin r → K) (w : E → G) :
    (weightedSpace v w).map coefficientColumns = Submodule.pi Set.univ (fibreSpace v w) := by
  classical
  unfold weightedSpace
  rw [Submodule.map_span]
  let S := Submodule.span K (coefficientColumns '' range (weightedColumn v w))
  have hsingle (g : G) (x : Fin r → K) (hx : x ∈ fibreSpace v w g) : Pi.single g x ∈ S := by
    exact Submodule.span_induction (p := fun x _ => Pi.single g x ∈ S)
      (by
        rintro _ ⟨e, he, rfl⟩
        change g = w e at he
        subst g
        rw [← coefficientColumns_weighted]
        exact Submodule.subset_span ⟨weightedColumn v w e, ⟨e, rfl⟩, rfl⟩)
      (by simp)
      (fun x y _ _ hx hy => by
        change LinearMap.single K (fun _ : G => Fin r → K) g (x + y) ∈ S
        rw [map_add]
        exact S.add_mem hx hy)
      (fun c x _ hx => by
        change LinearMap.single K (fun _ : G => Fin r → K) g (c • x) ∈ S
        rw [map_smul]
        exact S.smul_mem c hx) hx
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    rw [coefficientColumns_weighted]
    intro g _
    by_cases he : g = w e
    · subst g
      rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨e, rfl, rfl⟩
    · rw [Pi.single_eq_of_ne he]
      exact Submodule.zero_mem _
  · intro x hx
    change x ∈ S
    rw [← Finset.univ_sum_single x]
    exact S.sum_mem fun g _ => hsingle g (x g) (hx g (Set.mem_univ g))

theorem finrank_weightedSpace [Fintype G] (v : E → Fin r → K) (w : E → G) :
    Module.finrank K (weightedSpace v w) = fibreRankSum v (singletonLists w) := by
  let S := weightedSpace v w
  have he := (Submodule.equivMapOfInjective coefficientColumns coefficientColumns_injective S).finrank_eq
  rw [map_weightedSpace] at he
  let pie : Submodule.pi Set.univ (fibreSpace v w) ≃ₗ[K] (∀ g, fibreSpace v w g) := {
    toFun x g := ⟨x.val g, x.property g (Set.mem_univ g)⟩
    invFun x := ⟨fun g => (x g).val, fun g _ => (x g).property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  unfold fibreRankSum
  rw [finsum_eq_sum_of_fintype]
  exact he.trans (pie.finrank_eq.trans (Module.finrank_pi_fintype K))

/-- Transport weighted columns to a product of fields using a splitting. -/
noncomputable def splitColumns (φ : WeightAlgebra K G ≃ₐ[K] (I → K)) :
    (Fin r → WeightAlgebra K G) ≃ₗ[K] Journal.Determinant.SplitVector K I r :=
  LinearEquiv.piCongrRight fun _ => φ.toLinearEquiv

noncomputable def splitWeightedSpace (φ : WeightAlgebra K G ≃ₐ[K] (I → K))
    (v : E → Fin r → K) (w : E → G) : Submodule K (Journal.Determinant.SplitVector K I r) :=
  (weightedSpace v w).map (splitColumns φ).toLinearMap

theorem finrank_splitWeightedSpace [Fintype G] (φ : WeightAlgebra K G ≃ₐ[K] (I → K))
    (v : E → Fin r → K) (w : E → G) :
    Module.finrank K (splitWeightedSpace φ v w) = fibreRankSum v (singletonLists w) :=
  ((splitColumns φ).finrank_map_eq (weightedSpace v w)).trans (finrank_weightedSpace v w)

theorem splitWeightedSpace_coordinate_surjective (φ : WeightAlgebra K G ≃ₐ[K] (I → K))
    (v : E → Fin r → K) (w : E → G) {b : Fin r → E} (hb : IsColumnBasis v b) (c : I) :
    Function.Surjective (Journal.Determinant.coordinate (splitWeightedSpace φ v w) c) := by
  let linear := Journal.Determinant.coordinate (splitWeightedSpace φ v w) c
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← hb.linearIndependent.span_eq_top_of_card_eq_finrank'
    ((Module.finrank_pi K (ι := Fin r)).symm)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let e := b i
  let z : splitWeightedSpace φ v w := ⟨splitColumns φ (weightedColumn v w e),
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨e, rfl⟩)⟩
  let a := φ (weightSymbol K (w e)) c
  have hu : a * φ (weightSymbol K (-(w e))) c = 1 := by
    have h : weightSymbol K (w e) * weightSymbol K (-(w e)) = (1 : WeightAlgebra K G) := by
      simp [weightSymbol, AddMonoidAlgebra.one_def]
    simpa only [map_mul, Pi.mul_apply, map_one, Pi.one_apply] using congrFun (congrArg φ h) c
  have hane : a ≠ 0 := fun hz => one_ne_zero (by simpa only [hz, zero_mul] using hu.symm)
  have hz : linear z = a • v e := by
    funext j
    change φ (weightedColumn v w e j) c = a * v e j
    rw [weightedColumn, map_mul, φ.commutes]
    rfl
  refine ⟨a⁻¹ • z, ?_⟩
  change linear (a⁻¹ • z) = v e
  rw [map_smul, hz, smul_smul, inv_mul_cancel₀ hane, one_smul]

end Journal.Weights

#print axioms Journal.Weights.map_weightedSpace
#print axioms Journal.Weights.finrank_splitWeightedSpace
#print axioms Journal.Weights.splitWeightedSpace_coordinate_surjective
