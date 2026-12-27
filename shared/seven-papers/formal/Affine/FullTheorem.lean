import Affine.FullCanonical

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Field K]

/-- The exact normalization used in §1 of 2246. -/
theorem firstLevel_as_posterior_variance (f : (I → K) → ℝ) :
    firstLevel f = ∑ i, uniformVariance (posterior {i} f) := by
  have hm (i : I) : (𝔼 x, posterior {i} f x) = 𝔼 x, f x := by
    have he (y : I → K) : splice ∅ (0 : I → K) y = y := by funext j; simp [splice]
    have h := posterior_compose ∅ {i} f 0
    rw [empty_inter,posterior_splice,posterior_splice ∅] at h
    simpa only [he] using h
  unfold firstLevel
  apply sum_congr rfl
  intro i _
  rw [mass_singleton,uniformVariance,hm]
  rfl

/-- On a finite alphabet, one-sided invariance of an upper set implies
    that translation restricts to a permutation of it. This identifies
    the hypothesis in the rank proof with the stabilizer formulation. -/
theorem aperiodic_iff_trivial_stabilizer (O : LinearOrder K) :
    TranslationAperiodic K O ↔
    ∀ U : Set K, U.Nonempty → U ≠ Set.univ →
      (∀ a b, a ∈ U → @LE.le K O.toLE a b → b ∈ U) →
      ∀ d, (∀ x, x + d ∈ U ↔ x ∈ U) → d = 0 := by
  constructor
  · intro h U hn hp hu d hs
    exact h U hn hp hu d (fun x hx => (hs x).mpr hx)
  · intro h U hn hp hu d hs
    let T : U → U := fun x => ⟨x.val + d, hs x.val x.property⟩
    have hi : Function.Injective T := fun x y he =>
      Subtype.ext (add_right_cancel (congrArg Subtype.val he))
    have sur := Finite.injective_iff_surjective.mp hi
    apply h U hn hp hu d
    intro x
    refine ⟨fun hx => ?_,hs x⟩
    obtain ⟨y,hy⟩ := sur ⟨x + d,hx⟩
    have he : y.val = x := add_right_cancel (congrArg Subtype.val hy)
    exact he ▸ y.property

theorem prime_card_aperiodic (h : (Fintype.card K).Prime) (O : LinearOrder K) :
    TranslationAperiodic K O := by
  let _ : Fact (Fintype.card K).Prime := ⟨h⟩
  let e := ZMod.ringEquivOfPrime K h rfl
  intro U hn hp _ d hU
  by_contra hd
  obtain ⟨a,ha⟩ := hn
  apply hp
  apply Set.eq_univ_of_forall
  intro b
  have hd' : e.symm d ≠ 0 := fun he => hd (e.symm.injective (he.trans (map_zero e.symm).symm))
  obtain ⟨n,he⟩ := prime_translation_transitive (e.symm d) hd' (e.symm a) (e.symm b)
  have ht : a + n • d = b := e.symm.injective (by rw [map_add,map_nsmul,he])
  rw [← ht]
  clear ht he
  induction n with
  | zero => simpa using ha
  | succ n ih => simpa only [succ_nsmul,← add_assoc] using hU _ ih

/-- If the prescribed orders agree along a supported matching, no alphabet
    permutations are needed on its edges. -/
theorem common_matching_rigidity (L : Matrix I I K) (b : I → K) (hL : IsUnit L.det)
    (O P : I → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f)
    (hg : OrderedCoordinates P (f ∘ affineMap L b))
    (e : Equiv.Perm I) (hm : ∀ i, L⁻¹ i (e i) ≠ 0) (ho : ∀ i, O (e i) = P i) :
    f ∘ affineMap L b = f ∘ permuteCoordinates e.symm := by
  have he : firstLevel (f ∘ affineMap L b) = firstLevel f := by
    apply le_antisymm (firstLevel_comparison L b hL O f hf)
    have h := firstLevel_comparison L⁻¹ (-(L⁻¹ *ᵥ b)) (invertible_inverse_unit L hL)
      P (f ∘ affineMap L b) hg
    have hu : (f ∘ affineMap L b) ∘ affineMap L⁻¹ (-(L⁻¹ *ᵥ b)) = f := by
      funext x; simp [affineMap_cancel L b hL]
    rwa [hu] at h
  obtain ⟨p,hp⟩ := firstLevel_affine_matching L b hL O hap f hf he e hm
  rw [canonical_with_permutation O P f _ hf hg e.symm p hp]
  funext x
  apply congrArg f
  funext i
  simp [symbols,rankIdentification,← ho]

/-- All three clauses of Theorem 4 in the manuscript's original affine direction.
    The aperiodicity test concerns only the native orders, and disappears
    for fields of prime cardinality. -/
theorem theorem4 (L : Matrix I I K) (b : I → K) (hL : IsUnit L.det)
    (O : I → LinearOrder K)
    (hK : (Fintype.card K).Prime ∨ ∀ i, TranslationAperiodic K (O i))
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f) :
    let g := f ∘ affineMap L b
    firstLevel g ≤ firstLevel f ∧
    (firstLevel g = firstLevel f ↔ CoordinateSymbolEquivalent f g) ∧
    (∀ P, OrderedCoordinates P g → ∃ e : Equiv.Perm I, g =
      f ∘ symbols (fun i => rankIdentification (O i) (P (e i))) ∘ permuteCoordinates e) := by
  have hap : ∀ i, TranslationAperiodic K (O i) :=
    hK.elim (fun h i => prime_card_aperiodic h (O i)) id
  exact ⟨firstLevel_comparison L b hL O f hf, firstLevel_affine_eq_iff L b hL O hap f hf,
    fun P hg => monotone_affine_canonical L b hL O P hap f hf hg⟩

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.firstLevel_as_posterior_variance
#print axioms Affine.FiniteAlphabet.aperiodic_iff_trivial_stabilizer
#print axioms Affine.FiniteAlphabet.prime_card_aperiodic
#print axioms Affine.FiniteAlphabet.common_matching_rigidity
#print axioms Affine.FiniteAlphabet.theorem4
