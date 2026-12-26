import Extension.Linear
import Apps.Represented
import Weights.MatrixInput
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! From a rank representation to the ordered bases of the matrix theorem. -/
noncomputable section
open Set Journal.Weights
open scoped Matroid
namespace SS3
variable {E K G : Type*} [Field K] {M : Matroid E}

theorem ColumnRealization.linearModel {n : ℕ} {v : E → Fin n → K}
    (h : ColumnRealization M v) : LinearModel M K :=
  ⟨n, v, h.finrank_span_eq⟩

theorem LinearModel.restrict (h : LinearModel M K) (A : Set E) :
    LinearModel (M ↾ A) K := by
  classical
  obtain ⟨n,v,hv⟩ := h
  let w (e : E) := if e ∈ A then v e else 0
  refine ⟨n,w,fun X => ?_⟩
  have he : Submodule.span K (w '' X) = Submodule.span K (v '' (X ∩ A)) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨e,he,rfl⟩
      by_cases ha : e ∈ A
      · simp only [w, ite_eq_left ha]
        exact Submodule.subset_span ⟨e,⟨he,ha⟩,rfl⟩
      · simp [w,ha]
    · rintro _ ⟨e,⟨he,ha⟩,rfl⟩
      exact Submodule.subset_span ⟨e,he,by simp [w,ha]⟩
  rw [he,hv,rk,rk,Matroid.restrict_eRk_eq']

variable [Finite E]

theorem columns_of_span_rank {J : Type*} [Finite J] {v : E → J → K}
    (hv : ∀ X : Set E, Module.finrank K (Submodule.span K (v '' X)) = rk M X) :
    ColumnRealization M (normalizedColumns v) := by
  have hr : columnRank v = rank M := by
    have hu := hv univ
    rw [image_univ,rk,Matroid.eRk_univ_eq] at hu
    exact hu
  refine ⟨hr.symm,?_,fun X => (normalizedColumns_finrank v X).trans (hv X)⟩
  intro b
  rw [normalizedColumns_basis_iff]
  have he : LinearIndependent K (v ∘ b) ↔ columnRank v = rk M (range b) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, range_comp, hv]
  constructor
  · intro hb
    have hi : Function.Injective b := Function.Injective.of_comp hb.injective
    have hl : M.eRk (range b) = M.eRank := by
      have hh : rk M (range b) = rank M := (he.mp hb).symm.trans hr
      have hcast := congrArg (fun k : ℕ => (k : ℕ∞)) hh
      unfold rk rank at hcast
      rwa [ENat.natCast_toNat (M.isRkFinite_set _).eRk_lt_top.ne,
        ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)] at hcast
    have hI : M.Indep (range b) := by
      apply (Matroid.indep_iff_eRk_eq_encard_of_finite (toFinite _)).mpr
      have hcard : (range b).ncard = rank M := by
        rw [Set.ncard_range_of_injective hi, Nat.card_fin, hr]
      rw [hl, ← ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)]
      change (rank M : ℕ∞) = _
      rw [← hcard, Set.ncard_def, ENat.natCast_toNat (Set.encard_lt_top_iff.mpr (Set.toFinite (range b))).ne]
    exact ⟨hi, hI.isBase_of_eRk_ge (toFinite _) hl.ge⟩
  · rintro ⟨_,hb⟩
    apply he.mpr
    rw [rk,hb.eRk_eq_eRank]
    exact hr

theorem LinearModel.columns (h : LinearModel M K) :
    ∃ (n : ℕ) (v : E → Fin n → K), ColumnRealization M v := by
  obtain ⟨n,v,hv⟩ := h
  exact ⟨_,_,columns_of_span_rank hv⟩

theorem LinearModel.bound [CharZero K] [AddCommGroup G] (h : LinearModel M K)
    {W : E → Set G} (hv : Valid W) (hf : ∀ e, (W e).Finite) : Bound M W := by
  obtain ⟨_,_,hc⟩ := h.columns
  exact hc.bound_charZero W hf hv

end SS3
