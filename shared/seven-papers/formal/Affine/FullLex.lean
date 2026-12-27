import Affine.FullLexPair

open Finset Matrix

namespace Affine.FiniteAlphabet

universe u v

/-- 2246 §6, Theorem 6. For a prescribed product order, use the earliest
    factor as the first switch alphabet, and all later factors in their given
    lexicographic order as the second alphabet. -/
theorem nested_lex_three_of_equiv {R : Type*} [CommRing R] [Fintype R]
    {T : Type u} [Fintype T] [Nontrivial T] [LinearOrder T]
    {C : T → Type v} [∀ t, CommRing (C t)] [∀ t, Fintype (C t)] [∀ t, Nontrivial (C t)]
    (e : R ≃+* ∀ t, C t) (P : ∀ t, LinearOrder (C t)) :
    let ord := @LinearOrder.lift' _ _ (factorLex P) e e.injective
    ∃ (L : Matrix (Fin 3) (Fin 3) R) (f : (Fin 3 → R) → ℝ),
      IsUnit L.det ∧ BoolValued f ∧ OrderedCoordinates (fun _ => ord) f ∧
      let g := f ∘ affineMap L 0
      BoolValued g ∧ OrderedCoordinates (fun _ => ord) g ∧
      ¬ CoordinateSymbolEquivalent f g ∧ degreeMoment 1 f = degreeMoment 1 g ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
      (∀ α : ℝ, 0 < α → α < 1 → degreeMoment α g < degreeMoment α f) := by
  let t := (univ : Finset T).min' univ_nonempty
  have ht (j : T) : t ≤ j := min'_le _ _ (mem_univ _)
  let S := {j // j ≠ t}
  obtain ⟨j,hj⟩ := exists_ne t
  let _ : Inhabited S := ⟨⟨j,hj⟩⟩
  let B := ∀ j : S, C j.val
  let _ : Nontrivial B := Pi.nontrivial
  let _ : LinearOrder (C t) := P t
  let Q : LinearOrder B := factorLex (R := fun j : S => C j.val) (fun j => P j.val)
  let _ : LinearOrder B := Q
  let d : R ≃+* C t × B := e.trans (separateFactor t C)
  let ord := @LinearOrder.lift' _ _ (factorLex P) e e.injective
  apply Full.three_ordered_pair (A := C t) (B := B) d ord
  intro x y h
  exact Full.separate_min_mono P t ht (e x) (e y) h

/-- One CRT decomposition works for every choice of priority and local
    alphabet orders. The witnesses are allowed to depend on that choice. -/
theorem nonlocal_boolean_nested_lex_counterexample (R : Type u) [CommRing R] [Fintype R]
    [Nontrivial R] (hnl : ¬ IsLocalRing R) :
    ∃ (T : Type u) (_ : Fintype T) (_ : Nontrivial T) (C : T → Type u)
      (_ : ∀ t, CommRing (C t)) (_ : ∀ t, Fintype (C t)) (_ : ∀ t, IsLocalRing (C t))
      (e : R ≃+* ∀ t, C t),
      ∀ (_ : LinearOrder T) (P : ∀ t, LinearOrder (C t)),
        let ord := @LinearOrder.lift' _ _ (factorLex P) e e.injective
        ∃ (L : Matrix (Fin 3) (Fin 3) R) (f : (Fin 3 → R) → ℝ),
          IsUnit L.det ∧ BoolValued f ∧ OrderedCoordinates (fun _ => ord) f ∧
          let g := f ∘ affineMap L 0
          BoolValued g ∧ OrderedCoordinates (fun _ => ord) g ∧
          ¬ CoordinateSymbolEquivalent f g ∧ degreeMoment 1 f = degreeMoment 1 g ∧
          (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
          (∀ α : ℝ, 0 < α → α < 1 → degreeMoment α g < degreeMoment α f) := by
  classical
  let _ : IsArtinianRing R := isArtinian_of_finite
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have hnt : Nontrivial (MaximalSpectrum R) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hnl IsLocalRing.of_singleton_maximalSpectrum
  obtain ⟨n,hn,⟨e⟩⟩ := finite_ring_local_factors R
  let C (t : MaximalSpectrum R) := R ⧸ t.asIdeal ^ n
  let _ (t : MaximalSpectrum R) : Fintype (C t) := Fintype.ofFinite _
  let _ (t : MaximalSpectrum R) : IsLocalRing (C t) := maximal_power_quotient_local t hn
  refine ⟨MaximalSpectrum R,inferInstance,hnt,C,inferInstance,inferInstance,inferInstance,e,?_⟩
  intro priority P
  exact nested_lex_three_of_equiv (C := C) e P

/-- If the zero ring is admitted, no strict comparison is possible on it. -/
theorem trivial_ring_noise_eq {R : Type*} [CommRing R] [Fintype R] [Subsingleton R]
    (L : Matrix (Fin 3) (Fin 3) R) (f : (Fin 3 → R) → ℝ) (ρ : ℝ) :
    resamplingNoise ρ (f ∘ affineMap L 0) = resamplingNoise ρ f := by
  have he : f ∘ affineMap L 0 = f := funext fun x => congrArg f (Subsingleton.elim _ _)
  rw [he]

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.nested_lex_three_of_equiv
#print axioms Affine.FiniteAlphabet.nonlocal_boolean_nested_lex_counterexample
#print axioms Affine.FiniteAlphabet.trivial_ring_noise_eq
