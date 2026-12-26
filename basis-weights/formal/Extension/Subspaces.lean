import Extension.LinearMatroid
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open Set Submodule

namespace SS3

variable {K U ι : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

private noncomputable def subspaceVectors (V : ι → Submodule K U)
    (j : Σ i : ι, Fin (Module.finrank K (V i))) : U :=
  (Module.finBasis K (V j.1) j.2 : V j.1)

private theorem span_subspaceVectors (V : ι → Submodule K U) (J : Set ι) :
    span K (subspaceVectors V '' (Sigma.fst ⁻¹' J)) = ⨆ i ∈ J, V i := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨i, j⟩, hi, rfl⟩
    exact (le_iSup₂ (f := fun i (_ : i ∈ J) => V i) i hi)
      (Module.finBasis K (V i) j).property
  · refine iSup₂_le fun i hi => ?_
    let b := Module.finBasis K (V i)
    have hspan : span K (Set.range (fun j => (V i).subtype (b j))) = V i := by
      rw [Set.range_comp' (⇑(V i).subtype) (⇑b), ← Submodule.map_span, b.span_eq,
        Submodule.map_subtype_top]
    rw [← hspan]
    apply span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨i, j⟩, hi, rfl⟩

private noncomputable def subspaceColumns (V : ι → Submodule K U) :
    (Σ i : ι, Fin (Module.finrank K (V i))) → Fin (Module.finrank K U) → K :=
  (Module.finBasis K U).equivFun ∘ subspaceVectors V

variable [Finite ι]

/-- The column matroid whose columns are a basis of each subspace, retaining the group indices. -/
noncomputable def subspaceMatroid (V : ι → Submodule K U) :
    Matroid (Σ i : ι, Fin (Module.finrank K (V i))) :=
  colMat (subspaceColumns V)

@[simp] theorem subspaceMatroid_ground (V : ι → Submodule K U) :
    (subspaceMatroid V).E = univ :=
  colMat_ground _

theorem subspaceMatroid_linearModel (V : ι → Submodule K U) :
    LinearModel (subspaceMatroid V) K :=
  colMat_linearModel _

/-- The columns belonging to any collection of groups span its subspace sum. -/
theorem subspaceMatroid_rk (V : ι → Submodule K U) (J : Set ι) :
    rk (subspaceMatroid V) (Sigma.fst ⁻¹' J) = Module.finrank K (⨆ i ∈ J, V i : Submodule K U) := by
  let e := (Module.finBasis K U).equivFun
  rw [subspaceMatroid, colMat_rk]
  change Module.finrank K (span K ((fun j => e.toLinearMap (subspaceVectors V j)) ''
    (Sigma.fst ⁻¹' J))) = _
  rw [← Set.image_image (⇑e.toLinearMap) (subspaceVectors V) (Sigma.fst ⁻¹' J),
    ← Submodule.map_span, e.finrank_map_eq, span_subspaceVectors]

theorem subspaceMatroid_rank (V : ι → Submodule K U) :
    rank (subspaceMatroid V) = Module.finrank K (⨆ i, V i : Submodule K U) := by
  calc
    rank (subspaceMatroid V) =
        Module.finrank K (⨆ i ∈ (univ : Set ι), V i : Submodule K U) := by
      simpa only [Set.preimage_univ, rk, Matroid.eRk_univ_eq, rank] using
        subspaceMatroid_rk V univ
    _ = Module.finrank K (⨆ i, V i : Submodule K U) :=
      congrArg (fun P : Submodule K U => Module.finrank K P) iSup_univ

/-- A finite family of subspaces gives a same-field matroid model for all its group ranks. -/
theorem exists_subspace_matroid (V : ι → Submodule K U) :
    ∃ (M : Matroid (Σ i : ι, Fin (Module.finrank K (V i))))
      (c : (Σ i : ι, Fin (Module.finrank K (V i))) → ι),
      M.E = univ ∧ LinearModel M K ∧
        (∀ J : Set ι, rk M (c ⁻¹' J) = Module.finrank K (⨆ i ∈ J, V i : Submodule K U)) ∧
        rank M = Module.finrank K (⨆ i, V i : Submodule K U) :=
  ⟨subspaceMatroid V, Sigma.fst, subspaceMatroid_ground V, subspaceMatroid_linearModel V,
    subspaceMatroid_rk V, subspaceMatroid_rank V⟩

end SS3
