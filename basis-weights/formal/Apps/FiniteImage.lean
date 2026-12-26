import SS3.Reduction
import SS3.Small
import Weights.FiniteQuotient

open Set Journal.Weights
open scoped BigOperators

namespace SS3

variable {E G Q : Type*} [AddCommGroup G]

/-- Finite weight lists on a finite ground type give finitely many basis sums. -/
theorem sums_finite_of_lists [Finite E] (M : Matroid E) (W : E → Set G)
    (hf : ∀ e, (W e).Finite) : (sums M W).Finite := by
  classical
  let := Fintype.ofFinite E
  let U : Set G := insert 0 (⋃ e, W e)
  let : Finite U := (Set.finite_iUnion hf).insert 0
  refine (Set.finite_range (fun u : E → U => ∑ e, (u e : G))).subset ?_
  rintro _ ⟨B, _, f, hfB, rfl⟩
  let u (e : E) : U :=
    if he : e ∈ B then ⟨f e, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨e, hfB e he⟩)⟩
    else ⟨0, Set.mem_insert _ _⟩
  have hu (e : E) : (u e : G) = if e ∈ B then f e else 0 := by
    by_cases he : e ∈ B <;> simp [u, he]
  exact ⟨u, by simp only [hu, Finset.sum_ite_mem_eq]⟩

omit [AddCommGroup G] in
private theorem support_fibre_rank_subset (M : Matroid E) (W : E → Set G) :
    Function.support (fun g => rk M (fibre W g)) ⊆ ⋃ e, W e := by
  intro g hg
  by_contra h
  apply hg
  have hempty : fibre W g = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he =>
    h (Set.mem_iUnion.mpr ⟨e, he⟩)
  simp [hempty, rk]

/-- A projection injective on the union of the lists preserves the fibre rank sum. -/
private theorem mass_project_of_injOn [AddCommGroup Q] (M : Matroid E) (W : E → Set G)
    (q : G →+ Q) (hf : (⋃ e, W e).Finite) (hq : Set.InjOn q (⋃ e, W e)) :
    mass M (project q W) = mass M W := by
  classical
  let labels := hf.toFinset
  have hm (g : G) : g ∈ labels ↔ g ∈ ⋃ e, W e := hf.mem_toFinset
  have hInj : Set.InjOn q (labels : Set G) :=
    fun _ hx _ hy hxy => hq ((hm _).mp hx) ((hm _).mp hy) hxy
  have hSource : Function.support (fun g => rk M (fibre W g)) ⊆ (labels : Set G) :=
    fun g hg => (hm g).mpr (support_fibre_rank_subset M W hg)
  have hTarget : Function.support (fun b => rk M (fibre (project q W) b)) ⊆
      (labels.image q : Set Q) := by
    intro b hb
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp (support_fibre_rank_subset M (project q W) hb)
    obtain ⟨g, hg, rfl⟩ := he
    exact Finset.mem_image.mpr ⟨g, (hm g).mpr (Set.mem_iUnion.mpr ⟨e, hg⟩), rfl⟩
  unfold mass
  rw [finsum_eq_sum_of_support_subset _ hTarget, finsum_eq_sum_of_support_subset _ hSource,
    Finset.sum_image hInj]
  refine Finset.sum_congr rfl fun g hg => congrArg (rk M) ?_
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    have heq : x = g := hq (Set.mem_iUnion.mpr ⟨e, hx⟩) ((hm g).mp hg) hxe
    exact heq ▸ hx
  · intro he
    exact ⟨g, he, rfl⟩

/-- Aperiodic finite lists admit a finite weight group with the same basis-sum
cardinality and fibre rank sum. -/
theorem finite_image_model [Finite E] (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) (ha : Aperiodic (sums M W)) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (V : E → Set B),
      Valid V ∧ Aperiodic (sums M V) ∧ (sums M V).ncard = (sums M W).ncard ∧
        mass M V = mass M W := by
  let U : Set G := ⋃ e, W e
  let H := AddSubgroup.closure U
  let W₀ : E → Set H := fun e => H.subtype ⁻¹' W e
  have hWeight (e : E) {g : G} (hg : g ∈ W e) : g ∈ H :=
    AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨e, hg⟩)
  have hW : project H.subtype W₀ = W := by
    funext e
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hg
      exact ⟨⟨g, hWeight e hg⟩, hg, rfl⟩
  have hv₀ : Valid W₀ := by
    intro e
    obtain ⟨g, hg⟩ := hv e
    exact ⟨⟨g, hWeight e hg⟩, hg⟩
  have hf₀ (e : E) : (W₀ e).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (hf e)
  have hS : H.subtype '' sums M W₀ = sums M W := by
    rw [← sums_project, hW]
  have ha₀ : Aperiodic (sums M W₀) := by
    intro t ht
    have hPeriod : H.subtype t ∈ periods (H.subtype '' sums M W₀) := by
      apply mem_periods_iff_image_eq.mpr
      calc
        (fun x => x + H.subtype t) '' (H.subtype '' sums M W₀) =
            H.subtype '' ((fun x => x + t) '' sums M W₀) := by
          simp only [Set.image_image, map_add]
        _ = H.subtype '' sums M W₀ := by rw [mem_periods_iff_image_eq.mp ht]
    rw [hS] at hPeriod
    exact Subtype.ext (ha (H.subtype t) hPeriod)
  let : IsAddFG H := isAddFG_closure_finite (Set.finite_iUnion hf)
  have hLabels : (⋃ e, W₀ e).Finite := Set.finite_iUnion hf₀
  obtain ⟨B, hB, hBfin, q, hInj, hCard, hAper, _⟩ :=
    exists_aperiodic_finite_projection hLabels (sums_finite_of_lists M W₀ hf₀)
      (sums_nonempty M W₀ hv₀) ha₀ (by decide : 0 < 1) (noOneTorsion H)
  let : AddCommGroup B := hB
  refine ⟨B, hB, hBfin, project q W₀, hv₀.project q, ?_, ?_, ?_⟩
  · rwa [sums_project]
  · rw [sums_project, hCard, ← hS]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  · rw [mass_project_of_injOn M W₀ q hLabels hInj, ← hW]
    exact (mass_project_of_injOn M W₀ H.subtype hLabels Subtype.val_injective.injOn).symm

end SS3
