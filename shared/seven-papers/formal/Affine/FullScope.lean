import Affine.FullTheorem
import Affine.FullLex

open Matrix

namespace Affine.FiniteAlphabet

/-- The qualification about identical orders is essential. Merely using
    the same *family* of two different orders for both f and g does not
    imply a permutation of the raw coordinates. -/
theorem different_coordinate_orders_example :
    ∃ (O : Fin 2 → LinearOrder (ZMod 2)) (L : Matrix (Fin 2) (Fin 2) (ZMod 2))
      (b : Fin 2 → ZMod 2) (f : (Fin 2 → ZMod 2) → ℝ),
      IsUnit L.det ∧ OrderedCoordinates O f ∧
      let g := f ∘ affineMap L b
      OrderedCoordinates O g ∧ firstLevel g = firstLevel f ∧
      ¬ ∃ e : Equiv.Perm (Fin 2), g = f ∘ permuteCoordinates e := by
  let v : Fin 2 → ZMod 2 := ![0,1]
  let O (i : Fin 2) := priorityOrder (pointIndicator (v i))
  let L : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0,1;1,0]
  let b : Fin 2 → ZMod 2 := ![1,0]
  let F (i : Fin 2) (x : Fin 2 → ZMod 2) := pointIndicator (v i) (x i)
  have hL : IsUnit L.det := by
    unfold L
    rw [isUnit_iff_ne_zero, det_fin_two_of]
    decide
  have hF (i : Fin 2) : OrderedCoordinates O (F i) := by
    intro j x a c h
    by_cases he : i = j
    · subst j; simpa [F] using priority_mono (pointIndicator (v i)) h
    · simp [F,he]
  have hg : F 0 ∘ affineMap L b = F 1 := by
    funext x
    rcases Affine.bit_cases (x 1) with h|h <;>
      simp [F,v,affineMap,L,b,dotProduct,Fin.sum_univ_two,h,pointIndicator,
        show (1 : ZMod 2) + 1 = 0 by decide]
  have he := (prime_firstLevel_affine L b hL O (F 0) (hF 0)).2.mpr (by
    obtain ⟨e,h⟩ := prime_monotone_affine_canonical L b hL O O (F 0) (hF 0) (by rw [hg]; exact hF _)
    exact ⟨e,_,h⟩)
  refine ⟨O,L,b,F 0,hL,hF 0,?_,he,?_⟩
  · rw [hg]; exact hF _
  · rintro ⟨e,he'⟩
    have h := congrFun (hg.symm.trans he') 0
    norm_num [F,v,pointIndicator,permuteCoordinates] at h

/-- Mathlib's local rings are nontrivial. If one includes the zero ring among
    nonlocal rings, the strict part of Theorem 6 has this single obstruction. -/
theorem nonlocal_strict_noise_iff_nontrivial {R : Type*} [CommRing R] [Fintype R]
    (hnl : ¬ IsLocalRing R) :
    Nontrivial R ↔ ∃ (L : Matrix (Fin 3) (Fin 3) R) (f : (Fin 3 → R) → ℝ),
      IsUnit L.det ∧ BoolValued f ∧
        resamplingNoise (1/2) f < resamplingNoise (1/2) (f ∘ affineMap L 0) := by
  classical
  constructor
  · intro hR
    obtain ⟨T,_,_,C,_,_,_,e,h⟩ := nonlocal_boolean_nested_lex_counterexample R hnl
    let priority : LinearOrder T := linearOrderOfSTO WellOrderingRel
    let P (i : T) : LinearOrder (C i) := linearOrderOfSTO WellOrderingRel
    obtain ⟨L,f,hL,hb,_,_,_,_,_,hn,_⟩ := h priority P
    exact ⟨L,f,hL,hb,hn (1/2) (by norm_num) (by norm_num)⟩
  · rintro ⟨L,f,_,_,h⟩
    by_contra hn
    let _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hn
    exact h.ne' (trivial_ring_noise_eq L f _)

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.different_coordinate_orders_example
#print axioms Affine.FiniteAlphabet.nonlocal_strict_noise_iff_nontrivial
#print axioms Affine.FiniteAlphabet.theorem4
#print axioms Affine.FiniteAlphabet.prime_firstLevel_affine
#print axioms Affine.FiniteAlphabet.prime_monotone_affine_common_order
#print axioms Affine.FiniteAlphabet.nonlocal_boolean_nested_lex_counterexample
