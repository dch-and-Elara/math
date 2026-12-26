import Apps.FiniteImage
import Weights.Reduction

open Set Journal.Weights
open scoped BigOperators

namespace SS3

variable {E G Q : Type*}

private theorem mass_eq_finsum_on_labels (M : Matroid E) (W : E → Set G) (T : Set G)
    (hT : ∀ e, W e ⊆ T) : mass M W = ∑ᶠ g ∈ T, rk M (fibre W g) := by
  unfold mass
  rw [← finsum_mem_univ]
  apply finsum_mem_inter_support_eq'
  intro g hg
  refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
  by_contra h
  apply hg
  have hempty : fibre W g = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he =>
    h (hT e he)
  simp [hempty, rk]

variable [AddCommGroup G]

/-- A projection injective on all occurring labels reindexes the fibre rank sum. -/
private theorem torsion_mass_project_of_injOn [AddCommGroup Q] (M : Matroid E)
    (W : E → Set G) (q : G →+ Q) (hInj : Set.InjOn q (⋃ e, W e)) :
    mass M (project q W) = mass M W := by
  let U : Set G := ⋃ e, W e
  have hU (e : E) : W e ⊆ U := Set.subset_iUnion W e
  have hImage (e : E) : project q W e ⊆ q '' U := Set.image_mono (hU e)
  rw [mass_eq_finsum_on_labels M (project q W) _ hImage,
    mass_eq_finsum_on_labels M W U hU, finsum_mem_image hInj]
  refine finsum_mem_congr rfl fun g hg => congrArg (rk M) ?_
  ext e
  constructor
  · rintro ⟨x, hx, he⟩
    exact (hInj (hU e hx) hg he) ▸ hx
  · intro he
    exact ⟨g, he, rfl⟩

/-- A finite model preserves the sum count, aperiodicity, fibre rank sum, and
the condition that multiplication by `n` is injective. -/
theorem finite_torsion_model [Finite E] (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) (ha : Aperiodic (sums M W))
    {n : ℕ} (hn : 0 < n) (ht : NoNTorsion n G) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (V : E → Set B),
      Valid V ∧ Aperiodic (sums M V) ∧ (sums M V).ncard = (sums M W).ncard ∧
        mass M V = mass M W ∧ NoNTorsion n B := by
  let H := AddSubgroup.closure (⋃ e, W e)
  let W₀ : E → Set H := fun e => H.subtype ⁻¹' W e
  have hW : project H.subtype W₀ = W := by
    funext e
    apply Set.image_preimage_eq_iff.mpr
    intro g hg
    exact ⟨⟨g, AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨e, hg⟩)⟩, rfl⟩
  have hv₀ : Valid W₀ := by
    intro e
    have he : H.subtype '' W₀ e = W e := congrFun hW e
    exact Set.Nonempty.of_image (he.symm ▸ hv e)
  have hf₀ (e : E) : (W₀ e).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (hf e)
  have hS : H.subtype '' sums M W₀ = sums M W := by rw [← sums_project, hW]
  have ha₀ : Aperiodic (sums M W₀) :=
    aperiodic_of_injective_image H.subtype Subtype.val_injective (hS.symm ▸ ha)
  have ht₀ : NoNTorsion n H := by
    intro x hx
    apply Subtype.ext
    change H.subtype x = 0
    exact ht (H.subtype x) (by rw [← map_nsmul H.subtype, hx, map_zero])
  let : IsAddFG H := isAddFG_closure_finite (Set.finite_iUnion hf)
  obtain ⟨B, hB, hBfin, q, hInj, hCard, hAper, hTorsion⟩ :=
    exists_aperiodic_finite_projection (Set.finite_iUnion hf₀) (sums_finite_of_lists M W₀ hf₀)
      (sums_nonempty M W₀ hv₀) ha₀ hn ht₀
  let : AddCommGroup B := hB
  refine ⟨B, hB, hBfin, project q W₀, hv₀.project q, ?_, ?_, ?_, hTorsion⟩
  · rwa [sums_project]
  · rw [sums_project, hCard, ← hS]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  · rw [torsion_mass_project_of_injOn M W₀ q hInj, ← hW]
    exact (torsion_mass_project_of_injOn M W₀ H.subtype Subtype.val_injective.injOn).symm

end SS3
