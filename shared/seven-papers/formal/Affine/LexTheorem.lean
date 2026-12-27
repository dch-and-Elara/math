import Affine.LexInduction
import Mathlib.Order.PiLex

open Finset Matrix

namespace Affine.FiniteAlphabet

universe u v

variable {T : Type u} [Fintype T] [LinearOrder T] {R : T → Type v}

/-- Use the order of the factor indices as lexicographic priority.
    The individual orders may depend on the grouped coordinate. -/
@[instance_reducible] noncomputable def factorLex (O : ∀ t, LinearOrder (R t)) :
    LinearOrder (∀ t, R t) :=
  let _ : ∀ t, LinearOrder (R t) := O
  LinearOrder.lift' (toLex : (∀ t, R t) ≃ Lex (∀ t, R t)) toLex.injective

variable [∀ t, CommRing (R t)]

omit [Fintype T] in
def separateFactor (t : T) (R : T → Type v) [∀ k, CommRing (R k)] :
    (∀ k, R k) ≃+* R t × ∀ k : {k // k ≠ t}, R k.val where
  toEquiv := Equiv.piSplitAt t R
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem pairLex_cases {A B : Type*} (O : LinearOrder A) (P : LinearOrder B)
    (x y : A × B) (h : @LE.le _ (pairLex O P).toLE x y) :
    @LT.lt _ O.toLT x.1 y.1 ∨ (x.1 = y.1 ∧ @LE.le _ P.toLE x.2 y.2) := by
  let _ := O
  let _ := P
  exact Prod.Lex.toLex_le_toLex.mp (show toLex x ≤ toLex y from h)

theorem factorLex_separate_min (O : ∀ t, LinearOrder (R t)) (t : T) (ht : ∀ j, t ≤ j)
    (x y : ∀ k, R k)
    (h : @LE.le _ (pairLex (O t) (factorLex (R := fun k : {k // k ≠ t} => R k.val)
      (fun k => O k.val))).toLE (separateFactor t R x) (separateFactor t R y)) :
    @LE.le _ (factorLex O).toLE x y := by
  let _ : ∀ t, LinearOrder (R t) := O
  let S := {k // k ≠ t}
  change toLex x ≤ toLex y
  rcases pairLex_cases _ _ _ _ h with h|⟨he,h⟩
  · exact le_of_lt ⟨t,fun j hj => (not_lt_of_ge (ht j) hj).elim,h⟩
  · change x t = y t at he
    change toLex (fun k : S => x k.val) ≤ toLex (fun k : S => y k.val) at h
    rcases lt_or_eq_of_le h with h|h
    · obtain ⟨k,hk,hxy⟩ := h
      apply le_of_lt
      refine ⟨k.val,?_,hxy⟩
      intro j hj
      by_cases hj' : j = t
      · subst j; exact he
      · exact hk ⟨j,hj'⟩ hj
    · apply le_of_eq
      apply congrArg toLex
      funext j
      by_cases hj : j = t
      · subst j; exact he
      · exact congrFun (toLex.injective h) ⟨j,hj⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem factorLex_induction (n : ℕ) :
    ∀ (T : Type u) [Fintype T] [LinearOrder T] (R : T → Type v)
      [∀ t, CommRing (R t)] [∀ t, Fintype (R t)] [∀ t, IsLocalRing (R t)],
      Fintype.card T ≤ n → ∀ (O : I → ∀ t, LinearOrder (R t)),
        BooleanFirstMoment (fun i => factorLex (O i)) := by
  induction n with
  | zero =>
    intro T _ _ R _ _ _ hn O L b _ f _ _
    let _ : IsEmpty T := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    have he : f ∘ affineMap L b = f := by
      funext x
      exact congrArg f (Subsingleton.elim _ _)
    rw [he]
  | succ n ih =>
    intro T _ _ R _ _ _ hn O
    cases isEmpty_or_nonempty T with
    | inl h =>
      exact ih T R (by simp) O
    | inr h =>
      let t := (univ : Finset T).min' univ_nonempty
      have ht (j : T) : t ≤ j := min'_le _ _ (mem_univ _)
      let S := {k // k ≠ t}
      let _ : DecidableEq S := (inferInstance : LinearOrder S).toDecidableEq
      let R' (k : S) := R k.val
      let P (i : I) (k : S) := O i k.val
      have hs : Fintype.card S < Fintype.card T :=
        Fintype.card_subtype_lt (p := fun k => k ≠ t) (x := t) (by simp)
      have hp := ih S R' (by omega) P
      have hlocal := local_boolean_firstMoment (fun i => O i t)
      have hp' := boolean_firstMoment_product _ _ hlocal hp
      apply boolean_firstMoment_transport (separateFactor t R) _ _ _ hp'
      intro i x y hxy
      apply factorLex_separate_min (O i) t ht
      rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
      exact hxy

variable [∀ t, Fintype (R t)] [∀ t, IsLocalRing (R t)]

/-- 2246 §6, Theorem 5 for every finite linearly ordered family of finite
    commutative local rings, including coordinate-dependent factor orders. -/
theorem boolean_lex_firstMoment (O : I → ∀ t, LinearOrder (R t))
    (L : Matrix I I (∀ t, R t)) (b : I → ∀ t, R t) (hL : IsUnit L.det)
    (f : (I → ∀ t, R t) → ℝ)
    (hb : BoolValued f) (hf : OrderedCoordinates (fun i => factorLex (O i)) f) :
    degreeMoment 1 f ≤ degreeMoment 1 (f ∘ affineMap L b) :=
  factorLex_induction (Fintype.card T) T R le_rfl O L b hL f hb hf

/-- The same statement on the original ring, given its product coordinates. -/
theorem boolean_lex_firstMoment_of_equiv {A : Type*} [Fintype A] [CommRing A]
    (e : A ≃+* ∀ t, R t) (O : I → ∀ t, LinearOrder (R t))
    (L : Matrix I I A) (b : I → A) (hL : IsUnit L.det) (f : (I → A) → ℝ)
    (hb : BoolValued f)
    (hf : OrderedCoordinates (fun i => @LinearOrder.lift' _ _ (factorLex (O i)) e e.injective) f) :
    degreeMoment 1 f ≤ degreeMoment 1 (f ∘ affineMap L b) := by
  apply boolean_firstMoment_transport e _ (fun i => factorLex (O i)) _
    (factorLex_induction (Fintype.card T) T R le_rfl O) L b hL f hb hf
  intro i x y hxy
  change @LE.le _ (factorLex (O i)).toLE (e (e.symm x)) (e (e.symm y))
  rwa [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.factorLex_separate_min
#print axioms Affine.FiniteAlphabet.boolean_lex_firstMoment
#print axioms Affine.FiniteAlphabet.boolean_lex_firstMoment_of_equiv
