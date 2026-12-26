import Apps.Direct
import SS3.Kneser
import Mathlib.Algebra.Group.Pointwise.Set.Finite

open Set Journal.Weights
open scoped Pointwise

namespace SS3

/-- Aperiodic Kneser for finite summands in an arbitrary abelian group. -/
theorem kneser_finite_sets {G : Type*} [AddCommGroup G] (A B : Set G)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAf : A.Finite) (hBf : B.Finite)
    (ha : Aperiodic (A + B)) :
    A.ncard + B.ncard ≤ (A + B).ncard + 1 := by
  let H := AddSubgroup.closure (A ∪ B)
  let A₀ : Set H := H.subtype ⁻¹' A
  let B₀ : Set H := H.subtype ⁻¹' B
  have hRestrict {T : Set G} (hT : T ⊆ A ∪ B) : H.subtype '' (H.subtype ⁻¹' T) = T :=
    Set.image_preimage_eq_iff.mpr fun x hx => ⟨⟨x, AddSubgroup.subset_closure (hT hx)⟩, rfl⟩
  have hAimage : H.subtype '' A₀ = A := hRestrict Set.subset_union_left
  have hBimage : H.subtype '' B₀ = B := hRestrict Set.subset_union_right
  have hSumImage : H.subtype '' (A₀ + B₀) = A + B := by
    rw [Set.image_add H.subtype, hAimage, hBimage]
  have hA₀ : A₀.Nonempty := Set.Nonempty.of_image (hAimage.symm ▸ hA)
  have hB₀ : B₀.Nonempty := Set.Nonempty.of_image (hBimage.symm ▸ hB)
  have hA₀f : A₀.Finite := Set.Finite.preimage Subtype.val_injective.injOn hAf
  have hB₀f : B₀.Finite := Set.Finite.preimage Subtype.val_injective.injOn hBf
  have ha₀ : Aperiodic (A₀ + B₀) :=
    aperiodic_of_injective_image H.subtype Subtype.val_injective (hSumImage.symm ▸ ha)
  let : IsAddFG H := isAddFG_closure_finite (hAf.union hBf)
  obtain ⟨C, hC, hCf, q, hInj, hSize, haC, _⟩ :=
    exists_aperiodic_finite_projection (hA₀f.union hB₀f) (hA₀f.add hB₀f)
      (hA₀.add hB₀) ha₀ Nat.one_pos (noOneTorsion H)
  let : AddCommGroup C := hC
  let : Finite C := hCf
  have hQSum : q '' (A₀ + B₀) = q '' A₀ + q '' B₀ := Set.image_add q
  have hCard {T : Set H} (hT : T ⊆ A₀ ∪ B₀) : (q '' T).ncard = (H.subtype '' T).ncard :=
    (hInj.mono hT).ncard_image.trans (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  have hSumCard : (A₀ + B₀).ncard = (A + B).ncard :=
    (Set.ncard_image_of_injective (f := H.subtype) _ Subtype.val_injective).symm.trans
      (congrArg Set.ncard hSumImage)
  have h := kneser_aperiodic (q '' A₀) (q '' B₀) (hA₀.image q) (hB₀.image q) (hQSum ▸ haC)
  rwa [hCard Set.subset_union_left, hCard Set.subset_union_right, hAimage, hBimage,
    ← hQSum, hSize, hSumCard] at h

variable {E F G : Type*}

private theorem hasFiniteSupport_fibre_rank [Finite E] (M : Matroid E) (W : E → Set G)
    (hf : ∀ e, (W e).Finite) : Function.HasFiniteSupport (fun g => rk M (fibre W g)) := by
  refine (Set.finite_iUnion hf).subset ?_
  intro g hg
  by_contra h
  apply hg
  have hempty : fibre W g = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he =>
    h (Set.mem_iUnion.mpr ⟨e, he⟩)
  simp [hempty, rk]

/-- The fibre rank sum is additive on direct sums with finite lists. -/
theorem mass_directSum_infinite [Finite E] [Finite F] (M : Matroid E) (N : Matroid F)
    (W : E → Set G) (V : F → Set G) (hw : ∀ e, (W e).Finite) (hv : ∀ f, (V f).Finite) :
    mass (M.sum N) (sumWeights W V) = mass M W + mass N V := by
  have hleft (g : G) : Sum.inl ⁻¹' fibre (sumWeights W V) g = fibre W g := rfl
  have hright (g : G) : Sum.inr ⁻¹' fibre (sumWeights W V) g = fibre V g := rfl
  simp only [mass, rk_directSum, hleft, hright]
  exact finsum_add_distrib (hasFiniteSupport_fibre_rank M W hw) (hasFiniteSupport_fibre_rank N V hv)

end SS3
