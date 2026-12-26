import Determinant.Split
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

namespace Journal.Determinant

open scoped BigOperators

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

section Span

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module L N]

private def extendedSpan (f : M →ₛₗ[algebraMap K L] N) (S : Submodule K M) : Submodule L N :=
  Submodule.span L (Set.range fun x : S => f x.val)

private theorem mem_extendedSpan (f : M →ₛₗ[algebraMap K L] N) (S : Submodule K M) (x : S) :
    f x.val ∈ extendedSpan f S := Submodule.subset_span ⟨x, rfl⟩

private theorem extendedSpan_eq_span_basis (f : M →ₛₗ[algebraMap K L] N)
    (S : Submodule K M) {J : Type*} [Fintype J] (b : Module.Basis J K S) :
    extendedSpan f S = Submodule.span L (Set.range fun i => f (b i).val) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have h := congrArg (fun y : S => f y.val) (b.sum_repr x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smulₛₗ] at h
    change f x.val ∈ _
    rw [← h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact mem_extendedSpan f S (b i))

private theorem finrank_extendedSpan (f : M →ₛₗ[algebraMap K L] N)
    (S : Submodule K M) [Module.Finite K S]
    (h : LinearIndependent L (fun i => f (Module.finBasis K S i).val)) :
    Module.finrank L (extendedSpan f S) = Module.finrank K S := by
  rw [extendedSpan_eq_span_basis f S (Module.finBasis K S), finrank_span_eq_card h,
    Fintype.card_fin]

end Span

private def embedPi (K L J : Type*) [Field K] [Field L] [Algebra K L] :
    (J → K) →ₛₗ[algebraMap K L] (J → L) where
  toFun x j := algebraMap K L (x j)
  map_add' x y := funext fun j => map_add (algebraMap K L) (x j) (y j)
  map_smul' t x := funext fun j => map_mul (algebraMap K L) t (x j)

private theorem independent_embedPi [Finite I] {J : Type*} {v : J → I → K}
    (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => embedPi K L I (v i)) := by
  exact linearIndependent_algebraMap_comp_iff.mpr hv

private theorem embedPi_mem_extendedSpan_iff [Fintype I]
    (S : Submodule K (I → K)) {x : I → K} :
    embedPi K L I x ∈ extendedSpan (embedPi K L I) S ↔ x ∈ S := by
  classical
  refine ⟨?_, fun hx => mem_extendedSpan (embedPi K L I) S ⟨x, hx⟩⟩
  intro hx
  let b := Module.finBasis K S
  let v := fun i => (b i).val
  have hv : LinearIndependent K v :=
    b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hspan : Submodule.span K (Set.range v) ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact (b i).property)
  by_contra h
  have hsnoc := independent_embedPi (L := L) (hv.finSnoc (fun hi => h (hspan hi)))
  let vx : Fin (Module.finrank K S + 1) → I → K := Fin.snoc v x
  have heq : (fun i => embedPi K L I (vx i)) =
      (Fin.snoc (fun i => embedPi K L I (v i)) (embedPi K L I x) :
        Fin (Module.finrank K S + 1) → I → L) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [vx]
  change LinearIndependent L (fun i => embedPi K L I (vx i)) at hsnoc
  rw [heq, linearIndependent_finSnoc] at hsnoc
  exact hsnoc.2 ((extendedSpan_eq_span_basis (embedPi K L I) S b) ▸ hx)

variable {r : ℕ}

private def embedRows (K L I : Type*) [Field K] [Field L] [Algebra K L] (r : ℕ) :
    SplitVector K I r →ₛₗ[algebraMap K L] SplitVector L I r where
  toFun x i c := algebraMap K L (x i c)
  map_add' x y := funext fun i => funext fun c => map_add (algebraMap K L) (x i c) (y i c)
  map_smul' t x := funext fun i => funext fun c => map_mul (algebraMap K L) t (x i c)

private theorem independent_embedRows [Fintype I] {J : Type*} {v : J → SplitVector K I r}
    (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => embedRows K L I r (v i)) := by
  let flatK := (LinearEquiv.curry K K (Fin r) I).symm
  let flatL := (LinearEquiv.curry L L (Fin r) I).symm
  have hflat := independent_embedPi (L := L)
    (hv.map' flatK.toLinearMap (LinearMap.ker_eq_bot.mpr flatK.injective))
  exact LinearIndependent.of_comp flatL.toLinearMap hflat

private theorem detValue_embed (v : Fin r → SplitVector K I r) :
    detValue (fun i => embedRows K L I r (v i)) = embedPi K L I (detValue v) := by
  funext c
  rw [detValue_apply]
  change _ = algebraMap K L (detValue v c)
  rw [detValue_apply]
  exact ((algebraMap K L).map_det (Matrix.of fun i j => v i j c)).symm

private theorem detSpace_extend [Fintype I] (V : Submodule K (SplitVector K I r)) :
    detSpace (extendedSpan (embedRows K L I r) V) =
      extendedSpan (embedPi K L I) (detSpace V) := by
  classical
  let E := extendedSpan (embedRows K L I r) V
  let D := extendedSpan (embedPi K L I) (detSpace V)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    let b := Module.finBasis K V
    let w (j : Fin (Module.finrank K V)) := embedRows K L I r (b j).val
    have hspan (i : Fin r) : (v i).val ∈ Submodule.span L (Set.range w) :=
      (extendedSpan_eq_span_basis (embedRows K L I r) V b) ▸ (v i).property
    simp only [← Fintype.range_linearCombination, LinearMap.mem_range,
      Fintype.linearCombination_apply] at hspan
    choose coeff hcoeff using hspan
    let det := (Matrix.detRowAlternating (n := Fin r) (R := I → L)).toMultilinearMap.restrictScalars L
    change det (fun i => (v i).val) ∈ D
    rw [show (fun i => (v i).val) = fun i => ∑ j, coeff i j • w j from funext fun i => (hcoeff i).symm]
    rw [det.map_sum]
    refine D.sum_mem fun p _ => ?_
    rw [det.map_smul_univ]
    apply D.smul_mem
    change detValue (fun i => embedRows K L I r (b (p i)).val) ∈ D
    rw [detValue_embed]
    exact mem_extendedSpan (embedPi K L I) (detSpace V)
      ⟨_, Submodule.subset_span ⟨fun i => b (p i), rfl⟩⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have hx := x.property
    change x.val ∈ Submodule.span K _ at hx
    refine Submodule.span_induction
      (p := fun y _ => embedPi K L I y ∈ detSpace E) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      rw [← detValue_embed]
      apply Submodule.subset_span
      exact ⟨fun i => (⟨_, mem_extendedSpan (embedRows K L I r) V (v i)⟩ : E), rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact (detSpace E).add_mem hx hy
    · intro t x _ hx
      rw [map_smulₛₗ]
      exact (detSpace E).smul_mem _ hx

variable [Fintype I] {n : ℕ}

omit [Fintype I] in
private theorem coordinate_extend_surjective (V : Submodule K (SplitVector K I (n + 1)))
    {c : I} (h : Function.Surjective (coordinate V c)) :
    Function.Surjective (coordinate (extendedSpan (embedRows K L I (n + 1)) V) c) := by
  let V' := extendedSpan (embedRows K L I (n + 1)) V
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← (Pi.basisFun L (Fin (n + 1))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx⟩ := h (Pi.basisFun K (Fin (n + 1)) i)
  refine ⟨(⟨_, mem_extendedSpan (embedRows K L I (n + 1)) V x⟩ : V'), ?_⟩
  funext j
  change algebraMap K L (x.val j c) = Pi.basisFun L (Fin (n + 1)) i j
  have hj := congrFun hx j
  change x.val j c = Pi.basisFun K (Fin (n + 1)) i j at hj
  rw [hj]
  by_cases hij : j = i <;> simp [Pi.basisFun_apply, hij]

private theorem scalar_extend (D : Submodule K (I → K))
    (hscalar : ∀ a ∈ stabilizer D, ∃ t : K, a = fun _ => t)
    (a : I → L) (ha : a ∈ stabilizer (extendedSpan (embedPi K L I) D)) :
    ∃ t : L, a = fun _ => t := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    refine ⟨a i, funext fun j => ?_⟩
    by_contra h
    obtain ⟨b, hj, hi, hb⟩ := exists_separating_mask _ ha h
    have hbK : coordinateMask b ∈ stabilizer D := by
      rw [mem_stabilizer]
      intro x hx
      have hm := mem_stabilizer.mp hb _ (mem_extendedSpan (embedPi K L I) D ⟨x, hx⟩)
      apply (embedPi_mem_extendedSpan_iff (L := L) D).mp
      convert hm using 1
      funext c
      change algebraMap K L (coordinateMask b c * x c) =
        coordinateMask b c * algebraMap K L (x c)
      cases hbc : b c <;> simp [coordinateMask, hbc]
    obtain ⟨t, ht⟩ := hscalar (coordinateMask b) hbK
    have hj' : (1 : K) = t := by simpa [coordinateMask, hj] using congrFun ht j
    have hi' : (0 : K) = t := by simpa [coordinateMask, hi] using congrFun ht i
    exact one_ne_zero (hj'.trans hi'.symm)
  · exact ⟨0, funext fun i => (hI ⟨i⟩).elim⟩

/-- The determinant-space lemma over every field, including the finite fields covered
by the positive-characteristic addendum. -/
theorem split_determinant_space_dimension_all_fields
    (V : Submodule K (SplitVector K I (n + 1)))
    (hsurj : ∀ c, Function.Surjective (coordinate V c))
    (hscalar : ∀ a ∈ stabilizer (detSpace V), ∃ t : K, a = fun _ => t) :
    Module.finrank K V + 1 ≤ Module.finrank K (detSpace V) + (n + 1) := by
  let L := AlgebraicClosure K
  let V' := extendedSpan (embedRows K L I (n + 1)) V
  let D' := extendedSpan (embedPi K L I) (detSpace V)
  have hV : Module.finrank L V' = Module.finrank K V := by
    apply finrank_extendedSpan
    apply independent_embedRows
    exact (Module.finBasis K V).linearIndependent.map' V.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hD : Module.finrank L D' = Module.finrank K (detSpace V) := by
    apply finrank_extendedSpan
    apply independent_embedPi
    exact (Module.finBasis K (detSpace V)).linearIndependent.map' (detSpace V).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have heq : detSpace V' = D' := detSpace_extend V
  have h := finrank_le_detSpace_add V'
    (fun c => coordinate_extend_surjective V (hsurj c))
    (fun a ha => scalar_extend (detSpace V) hscalar a (by rwa [heq] at ha))
  rw [heq, hV, hD] at h
  omega

#print axioms split_determinant_space_dimension_all_fields

end Journal.Determinant
