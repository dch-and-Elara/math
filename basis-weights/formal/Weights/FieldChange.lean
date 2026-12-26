import Weights.Represented
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

namespace Journal.Weights

open Set
open scoped BigOperators

variable {K L E G : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup G] {r : ℕ}

abbrev extendColumn (v : E → Fin r → K) : E → Fin r → L :=
  fun e i => algebraMap K L (v e i)

theorem isColumnBasis_extend_iff (v : E → Fin r → K) (b : Fin r → E) :
    IsColumnBasis (extendColumn (L := L) v) b ↔ IsColumnBasis v b := by
  unfold IsColumnBasis
  change ((algebraMap K L).mapMatrix (basisMatrix v b)).det ≠ 0 ↔ _
  rw [← RingHom.map_det, map_ne_zero_iff _ (algebraMap K L).injective]

theorem singleBasisSums_extend (v : E → Fin r → K) (w : E → G) :
    singleBasisSums (extendColumn (L := L) v) w = singleBasisSums v w := by
  ext g
  exact ⟨fun ⟨b, hb, hg⟩ => ⟨b, (isColumnBasis_extend_iff v b).mp hb, hg⟩,
    fun ⟨b, hb, hg⟩ => ⟨b, (isColumnBasis_extend_iff v b).mpr hb, hg⟩⟩

/-- Extending scalars on a finite coordinate space preserves the dimension of
    the span of any specified columns. -/
theorem finrank_span_extend (s : Set (Fin r → K)) :
    Module.finrank L (Submodule.span L ((fun x i => algebraMap K L (x i)) '' s)) =
      Module.finrank K (Submodule.span K s) := by
  let f : (Fin r → K) →ₛₗ[algebraMap K L] (Fin r → L) := {
    toFun := fun x i => algebraMap K L (x i)
    map_add' := fun x y => funext fun i => map_add _ (x i) (y i)
    map_smul' := fun c x => funext fun i => map_mul _ c (x i) }
  let S := Submodule.span K s
  let b := Module.finBasis K S
  let T := Submodule.span L (f '' s)
  let U := Submodule.span L (Set.range fun i => f (b i).val)
  have hx : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    exact Submodule.span_induction (p := fun x _ => f x ∈ T)
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact T.add_mem hx hy)
      (fun c x _ hx => by rw [map_smulₛₗ]; exact T.smul_mem _ hx) hx
  have he : T = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      let y : S := ⟨x, Submodule.subset_span hx⟩
      have h := congrArg (fun z : S => f z.val) (b.sum_repr y)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smulₛₗ] at h
      change f y.val ∈ U
      rw [← h]
      exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hx _ (b i).property
  have hi : LinearIndependent K (fun i => (b i).val) :=
    b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hi' : LinearIndependent L (fun i => f (b i).val) :=
    linearIndependent_algebraMap_comp_iff.mpr hi
  change Module.finrank L T = Module.finrank K S
  rw [he]
  exact (finrank_span_eq_card hi').trans (Fintype.card_fin _)

omit [AddCommGroup G] in
theorem fibreRankSum_extend (v : E → Fin r → K) (W : E → Set G) :
    fibreRankSum (extendColumn (L := L) v) W = fibreRankSum v W := by
  apply finsum_congr
  intro g
  have he : (fun x : Fin r → K => fun i => algebraMap K L (x i)) '' (v '' {e | g ∈ W e}) =
      extendColumn (L := L) v '' {e | g ∈ W e} := by rw [Set.image_image]
  exact (congrArg (fun t => Module.finrank L (Submodule.span L t)) he).symm.trans
    (finrank_span_extend (v '' {e | g ∈ W e}))

end Journal.Weights

#print axioms Journal.Weights.isColumnBasis_extend_iff
#print axioms Journal.Weights.singleBasisSums_extend
#print axioms Journal.Weights.fibreRankSum_extend
