import Extension.Linear
import Mathlib.LinearAlgebra.Dual.Lemmas

open Set Submodule LinearMap

namespace SS3

private theorem range_eq_span_basis_image {K V W ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (b : Module.Basis ι K V) (f : V →ₗ[K] W) :
    LinearMap.range f = span K (Set.range (fun i => f (b i))) := by
  rw [Set.range_comp' (⇑f) (⇑b),
    ← Submodule.map_span, b.span_eq, Submodule.map_top]

private theorem finrank_ker_domRestrict {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (p : Submodule K V) :
    Module.finrank K (ker (f.domRestrict p)) = Module.finrank K (ker f ⊓ p : Submodule K V) := by
  have hker : ker (f.domRestrict p) = (ker f ⊓ p).comap p.subtype := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property⟩, fun hx => hx.1⟩
  rw [hker]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq

/-- The coordinate functionals on the space of relations satisfy the dual rank formula. -/
private theorem finrank_span_relation_coordinates {K ι W : Type*} [Field K] [Finite ι]
    [AddCommGroup W] [Module K W] (f : (ι → K) →ₗ[K] W) (s : Set ι) :
    Module.finrank K (span K ((fun i => (LinearMap.proj i).comp (ker f).subtype) '' s)) +
        Module.finrank K (LinearMap.range f) =
      Module.finrank K (span K ((fun i => f (Pi.basisFun K ι i)) '' sᶜ)) + s.ncard := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (sᶜ : Set ι)
  let p := Pi.spanSubset K sᶜ
  let restrict : (ι → K) →ₗ[K] (s → K) := LinearMap.funLeft K K Subtype.val
  let q := restrict.domRestrict (ker f)
  have hrestrict : ker restrict = p := by
    ext x
    simp [restrict, p, Pi.mem_spanSubset_iff, funext_iff]
  have hcommon : Module.finrank K (ker q) = Module.finrank K (ker (f.domRestrict p)) := by
    rw [finrank_ker_domRestrict, finrank_ker_domRestrict, hrestrict, inf_comm]
  have hrange : LinearMap.range (f.domRestrict p) =
      span K ((fun i => f (Pi.basisFun K ι i)) '' sᶜ) := by
    rw [LinearMap.range_domRestrict, show p = span K (Pi.basisFun K ι '' sᶜ) from rfl,
      Submodule.map_span, Set.image_image]
  have hp : Module.finrank K p = sᶜ.ncard := by
    have hi := (Pi.basisFun K ι).linearIndependent.comp (fun i : (sᶜ : Set ι) => (i : ι))
      Subtype.val_injective
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    change Module.finrank K (span K (Pi.basisFun K ι '' sᶜ)) = _
    rw [← show Set.range (⇑(Pi.basisFun K ι) ∘ (Subtype.val : (sᶜ : Set ι) → ι)) =
        Pi.basisFun K ι '' sᶜ by rw [Set.range_comp, Subtype.range_coe]]
    exact finrank_span_eq_card hi
  let coord : ι → Module.Dual K (ker f) := fun i => (LinearMap.proj i).comp (ker f).subtype
  have hq : LinearMap.range q.dualMap = span K (coord '' s) := by
    rw [range_eq_span_basis_image (Pi.basisFun K s).dualBasis]
    have heval (i : s) : q.dualMap ((Pi.basisFun K s).dualBasis i) = coord i := by
      apply LinearMap.ext
      intro x
      simp [q, restrict, coord]
    simp_rw [heval]
    exact congrArg (span K) ((Set.range_comp coord Subtype.val).trans
      (congrArg (Set.image coord) (Subtype.range_coe (s := s))))
  have hfull := f.finrank_range_add_finrank_ker
  have hpart := (f.domRestrict p).finrank_range_add_finrank_ker
  have hproj := q.finrank_range_add_finrank_ker
  rw [← q.finrank_range_dualMap_eq_finrank_range, hq, hcommon] at hproj
  rw [hrange, hp] at hpart
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hfull
  have hcard := Set.ncard_add_ncard_compl s
  change Module.finrank K (span K (coord '' s)) + _ = _
  omega

/-- Over any field, a column model of a finite matroid gives one of its dual. -/
theorem LinearModel.dual {E K : Type*} [Field K] [Finite E] {M : Matroid E}
    (h : LinearModel M K) : LinearModel M✶ K := by
  classical
  obtain ⟨n, v, hv⟩ := h
  let b := Pi.basisFun K M.E
  let f := b.constr K (fun i : M.E => v i)
  have hf : (fun i : M.E => f (b i)) = (fun i : M.E => v (i : E)) :=
    funext fun i => b.constr_basis K _ i
  have hfull : Module.finrank K (LinearMap.range f) = rank M := by
    rw [range_eq_span_basis_image b f, hf]
    rw [Set.range_comp' v (Subtype.val : M.E → E), Subtype.range_coe,
      hv, rk, rank, M.eRank_def]
  let coord : M.E → Module.Dual K (ker f) := fun i => (LinearMap.proj i).comp (ker f).subtype
  let a := (Module.finBasis K (Module.Dual K (ker f))).equivFun
  let w : E → Fin (Module.finrank K (Module.Dual K (ker f))) → K :=
    fun e => if he : e ∈ M.E then a (coord ⟨e, he⟩) else 0
  refine ⟨_, w, fun X => ?_⟩
  let s : Set M.E := Subtype.val ⁻¹' X
  have hcard : s.ncard = (X ∩ M.E).ncard := by
    have hs : Subtype.val '' s = X ∩ M.E := by
      ext e
      simp [s, and_comm]
    rw [← hs, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcompl : Subtype.val '' sᶜ = M.E \ X := by
    ext e
    simp [s, and_comm]
  have hspan : span K (w '' X) = (span K (coord '' s)).map a.toLinearMap := by
    rw [Submodule.map_span]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨e, heX, rfl⟩
      by_cases he : e ∈ M.E
      · rw [show w e = a (coord ⟨e, he⟩) from dite_eq_left he]
        exact Submodule.subset_span ⟨_, ⟨⟨e, he⟩, heX, rfl⟩, rfl⟩
      · rw [show w e = 0 from dite_eq_right he]
        exact Submodule.zero_mem _
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨i, hi, dite_eq_left i.property⟩
  have hrel := finrank_span_relation_coordinates f s
  change Module.finrank K (span K (coord '' s)) + _ =
     Module.finrank K (span K ((fun i => f (b i)) '' sᶜ)) + _ at hrel
  rw [hf] at hrel
  rw [show (fun i : M.E => v i) '' sᶜ = v '' (Subtype.val '' sᶜ) from
      (Set.image_image v Subtype.val sᶜ).symm, hcompl, hv, hfull, hcard] at hrel
  have hdual : rk M✶ X + rank M = rk M (M.E \ X) + (X ∩ M.E).ncard := by
    have h₁ : M✶.eRk X ≠ ⊤ :=
      Matroid.eRk_ne_top_iff.mpr (M✶.isRkFinite_set X)
    have h₂ : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
    have h₃ : M.eRk (M.E \ X) ≠ ⊤ :=
      Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_set _)
    have h₄ : (X ∩ M.E).encard ≠ ⊤ := (Set.toFinite _).encard_lt_top.ne
    simpa only [ENat.toNat_add h₁ h₂, ENat.toNat_add h₃ h₄, rk, rank, Set.ncard_def] using
      congrArg ENat.toNat (M.eRk_dual_add_eRank' X)
  rw [hspan, a.finrank_map_eq]
  omega

end SS3
