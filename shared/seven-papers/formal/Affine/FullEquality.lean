import Affine.FullBlock

open Finset Matrix

namespace Affine.FiniteAlphabet

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Field K]
set_option linter.unusedSectionVars false

namespace Full

theorem diagonal_symbols [LinearOrder I] (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (hd : ∀ i, A i i ≠ 0) (O : I → LinearOrder K)
    (hap : ∀ i, TranslationAperiodic K (O i))
    (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates O f) (he : firstLevel g = firstLevel f) :
    ∃ p : I → Equiv.Perm K, g = f ∘ symbols p := by
  let p (i : I) := (rankList (observedOrder g i)).symm.trans (rankList (O i))
  refine ⟨p,?_⟩
  funext y
  obtain ⟨z,hz⟩ := (affineBijection A b hA).surjective y
  change affineMap A b z = y at hz
  let x (i : I) := (rankList (O i)).symm (z i)
  have hx : unrank O x = z := by funext i; simp [x,unrank]
  have h := fixed_diagonal A b hA hd O hap f g hfg hf he x
  have ht : unrank O (rankMap A b O (observedOrder g) x) = symbols p y := by
    funext i
    simp only [unrank,rankMap,hx,hz]
    rfl
  rw [hx,ht] at h
  exact (show g y = f z by rw [hfg,Function.comp_apply,hz]).trans h.symm

theorem row_matching_symbols (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (O : I → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates O f) (he : firstLevel g = firstLevel f)
    (e : Equiv.Perm I) (hm : ∀ i, A i (e i) ≠ 0) :
    ∃ p : I → Equiv.Perm K, g = f ∘ symbols p ∘ permuteCoordinates e.symm := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let C := A.submatrix e.symm id
  let d := b ∘ e.symm
  let G := g ∘ permuteCoordinates e
  have hC : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    unfold C
    rw [det_permute]
    have hu := Units.ne_zero (Equiv.Perm.sign e.symm |>.map (Int.castRingHom K).toMonoidHom)
    exact mul_ne_zero hu hA.ne_zero
  have hd (i : I) : C i i ≠ 0 := by
    simpa [C] using hm (e.symm i)
  have hfg' : f = G ∘ affineMap C d := by
    rw [hfg]
    funext x
    apply congrArg g
    funext i
    change affineMap A b x i = affineMap C d x (e i)
    simp [affineMap,C,d,mulVec,dotProduct]
  have heq : CoordinateSymbolEquivalent g G :=
    ⟨e,fun _ => Equiv.refl _,rfl⟩
  obtain ⟨p,hp⟩ := diagonal_symbols C d hC hd O hap f G hfg' hf
    ((firstLevel_symbol_equivalent heq).trans he)
  refine ⟨p,?_⟩
  funext x
  have h := congrFun hp (permuteCoordinates e.symm x)
  have hu : permuteCoordinates e (permuteCoordinates e.symm x) = x := by
    funext i; simp [permuteCoordinates]
  simpa only [G,Function.comp_apply,hu] using h

end Full

/-- Every supported matching of the inverse observation works. -/
theorem firstLevel_affine_matching (L : Matrix I I K) (b : I → K) (hL : IsUnit L.det)
    (O : I → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f)
    (he : firstLevel (f ∘ affineMap L b) = firstLevel f)
    (e : Equiv.Perm I) (hm : ∀ i, L⁻¹ i (e i) ≠ 0) :
    ∃ p : I → Equiv.Perm K, f ∘ affineMap L b = f ∘ symbols p ∘ permuteCoordinates e.symm := by
  have hfg : f = (f ∘ affineMap L b) ∘ affineMap L⁻¹ (-(L⁻¹ *ᵥ b)) := by
    funext x; simp [affineMap_cancel L b hL]
  exact Full.row_matching_symbols _ _ (invertible_inverse_unit L hL) O hap _ _ hfg hf he e hm

/-- 2246 Theorem 4, equality characterization on every finite field with
    translation-aperiodic native upper segments. No order on g is assumed. -/
theorem firstLevel_affine_eq_iff (L : Matrix I I K) (b : I → K) (hL : IsUnit L.det)
    (O : I → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f) :
    firstLevel (f ∘ affineMap L b) = firstLevel f ↔
      CoordinateSymbolEquivalent f (f ∘ affineMap L b) := by
  refine ⟨fun he => ?_,firstLevel_symbol_equivalent⟩
  obtain ⟨e,hm⟩ := determinant_support_matching L⁻¹ (invertible_inverse_unit L hL).ne_zero
  exact ⟨e.symm,firstLevel_affine_matching L b hL O hap f hf he e hm⟩

theorem prime_firstLevel_affine {p : ℕ} [Fact p.Prime]
    (L : Matrix I I (ZMod p)) (b : I → ZMod p) (hL : IsUnit L.det)
    (O : I → LinearOrder (ZMod p)) (f : (I → ZMod p) → ℝ) (hf : OrderedCoordinates O f) :
    firstLevel (f ∘ affineMap L b) ≤ firstLevel f ∧
    (firstLevel (f ∘ affineMap L b) = firstLevel f ↔
      CoordinateSymbolEquivalent f (f ∘ affineMap L b)) :=
  ⟨firstLevel_comparison L b hL O f hf,
    firstLevel_affine_eq_iff L b hL O (fun i => prime_order_aperiodic (O i)) f hf⟩

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.firstLevel_affine_matching
#print axioms Affine.FiniteAlphabet.firstLevel_affine_eq_iff
#print axioms Affine.FiniteAlphabet.prime_firstLevel_affine
