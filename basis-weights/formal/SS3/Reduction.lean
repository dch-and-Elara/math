import SS3.Defs
import Mathlib.GroupTheory.Coset.Card

/-! Projection by the actual period group and maximal enlargement of lists.
Nothing in these reductions requires a matrix representation or a simple matroid. -/
noncomputable section
open Journal.Weights Set
namespace SS3

variable {E G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

theorem Valid.project {W : E → Set G} (hv : Valid W) (q : G →+ Q) :
    Valid (SS3.project q W) := fun e => (hv e).image q

theorem sums_mono (M : Matroid E) {W V : E → Set G} (h : ∀ e, W e ⊆ V e) :
    sums M W ⊆ sums M V := by
  rintro _ ⟨B,hB,f,hf,rfl⟩
  exact ⟨B,hB,f,fun e he => h e (hf e he),rfl⟩

theorem sums_project (M : Matroid E) (W : E → Set G) (q : G →+ Q) :
    sums M (project q W) = q '' sums M W := by
  classical
  ext z
  constructor
  · rintro ⟨B,hB,f,hf,rfl⟩
    have hpre (e : E) : ∃ g : G, e ∈ B → g ∈ W e ∧ q g = f e := by
      by_cases he : e ∈ B
      · obtain ⟨g,hg,hq⟩ := hf e he
        exact ⟨g,fun _ => ⟨hg,hq⟩⟩
      · exact ⟨0,fun h => (he h).elim⟩
    choose F hF using hpre
    refine ⟨_,⟨B,hB,F,fun e he => (hF e he).1,rfl⟩,?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun e he => (hF e he).2
  · rintro ⟨_,⟨B,hB,f,hf,rfl⟩,rfl⟩
    exact ⟨B,hB,q ∘ f,fun e he => ⟨_,hf e he,rfl⟩,(map_sum q f B).symm⟩

theorem projected_aperiodic (M : Matroid E) (W : E → Set G) :
    Aperiodic (sums M (project (periodQuotient (sums M W)) W)) := by
  rw [sums_project]
  exact aperiodic_image_periodQuotient _

theorem bound_of_projected (M : Matroid E) (W : E → Set G)
    (hp : FineBound M (project (periodQuotient (sums M W)) W)) : Bound M W := by
  unfold FineBound at hp
  rw [sums_project] at hp
  have h := Nat.mul_le_mul_left (Nat.card (periods (sums M W))) hp
  rw [Nat.mul_add _ (Set.ncard _), ← ncard_eq_card_periods_mul] at h
  exact h

variable [Finite E] [Finite G]

omit [AddCommGroup G] in
theorem mass_mono (M : Matroid E) {W V : E → Set G} (h : ∀ e, W e ⊆ V e) :
    mass M W ≤ mass M V := by
  classical
  let := Fintype.ofFinite G
  unfold mass
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun g _ => ?_
  exact ENat.toNat_le_toNat (M.eRk_mono (show fibre W g ⊆ fibre V g from
    fun e he => h e he)) (M.isRkFinite_set _).eRk_lt_top.ne

/-- A maximal family exists in the finite lattice of list assignments. -/
theorem saturate (M : Matroid E) (W : E → Set G) :
    ∃ V, (∀ e, W e ⊆ V e) ∧ sums M V = sums M W ∧ Saturated M V := by
  classical
  let P : Set (E → Set G) := {V | W ≤ V ∧ sums M V ⊆ sums M W}
  have hP : P.Nonempty := ⟨W,le_rfl,Subset.rfl⟩
  obtain ⟨V,hV,hm⟩ := Set.Finite.exists_maximalFor id P (Set.toFinite _) hP
  obtain ⟨hWV,hsub⟩ := hV
  refine ⟨V,hWV,Subset.antisymm hsub (sums_mono _ hWV),?_⟩
  intro T hVT hT
  exact hm (show T ∈ P from ⟨le_trans hWV hVT, hT.trans hsub⟩) hVT

/-- This is the counterexample form of the full quotient and saturation reduction. -/
theorem saturated_counterexample {M : Matroid E} {W : E → Set G} (hv : Valid W)
    (h : ¬ Bound M W) :
    ∃ V : E → Set (G ⧸ periods (sums M W)), Valid V ∧ Saturated M V ∧
      Aperiodic (sums M V) ∧ ¬ FineBound M V := by
  let q := periodQuotient (sums M W)
  obtain ⟨V,hV,hs,ht⟩ := saturate M (project q W)
  refine ⟨V,fun e => (hv.project q e).mono (hV e),ht,?_,?_⟩
  · rw [hs]
    exact projected_aperiodic M W
  · intro hf
    apply h
    apply bound_of_projected
    unfold FineBound at hf ⊢
    rw [hs] at hf
    exact le_trans (Nat.add_le_add_left (mass_mono M hV) _) hf

end SS3
