import Affine.LexLoss

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

variable {I A B : Type*} [Fintype I] [DecidableEq I]
  [CommRing A] [CommRing B] [Fintype A] [Fintype B]

/-- The universal Boolean first-moment assertion for one family of alphabet orders. -/
def BooleanFirstMoment (O : I → LinearOrder A) : Prop :=
  ∀ (L : Matrix I I A) (b : I → A), IsUnit L.det →
    ∀ f : (I → A) → ℝ, BoolValued f → OrderedCoordinates O f →
      degreeMoment 1 f ≤ degreeMoment 1 (f ∘ affineMap L b)

theorem local_boolean_firstMoment [IsLocalRing A] (O : I → LinearOrder A) :
    BooleanFirstMoment O :=
  fun L b hL f _ hf => local_degree_moment L b hL O f hf one_pos le_rfl

omit [DecidableEq I] [Fintype A] [Fintype B] in
theorem affine_apply_hom (e : A →+* B) (L : Matrix I I A) (b x : I → A) :
    e ∘ affineMap L b x = affineMap (L.map e) (e ∘ b) (e ∘ x) := by
  funext i
  simp [Function.comp_def,affineMap,mulVec,dotProduct]

omit [Fintype A] [Fintype B] in
theorem determinant_map_unit (e : A →+* B) (L : Matrix I I A) (hL : IsUnit L.det) :
    IsUnit (L.map e).det := by
  change IsUnit (e.mapMatrix L).det
  rw [← e.map_det L]
  exact hL.map e

theorem boolean_firstMoment_transport (e : A ≃+* B) (O : I → LinearOrder A)
    (P : I → LinearOrder B)
    (ho : ∀ i a b, @LE.le B (P i).toLE a b → @LE.le A (O i).toLE (e.symm a) (e.symm b))
    (hp : BooleanFirstMoment P) : BooleanFirstMoment O := by
  intro L b hL f hb hf
  let F (x : I → B) := f (e.symm.toEquiv ∘ x)
  have hF : OrderedCoordinates P F := by
    intro i x a b hab
    exact ordered_alphabet_equiv e.symm.toEquiv O f hf i x (ho i a b hab)
  have h := hp (L.map e.toRingHom) (e.toRingHom ∘ b)
    (determinant_map_unit e.toRingHom L hL) F (fun _ => hb _) hF
  have h1 : (fun x => F (e.toEquiv ∘ x)) = f := by
    funext x
    simp [F,Function.comp_def]
  have h2 : (fun x => (F ∘ affineMap (L.map e.toRingHom) (e.toRingHom ∘ b))
      (e.toEquiv ∘ x)) = f ∘ affineMap L b := by
    funext x
    change F (affineMap (L.map e.toRingHom) (e.toRingHom ∘ b) (e.toRingHom ∘ x)) = _
    rw [← affine_apply_hom]
    exact congrFun h1 (affineMap L b x)
  conv_lhs => rw [← h1, degreeMoment_alphabet_equiv]
  conv_rhs => rw [← h2, degreeMoment_alphabet_equiv]
  exact h

/-- A common first factor can be prepended. The tail need not be local.
    The proof uses the bilinear rearrangement on all transformed pairs of tail slices. -/
theorem boolean_firstMoment_product (O : I → LinearOrder A) (P : I → LinearOrder B)
    (ho : BooleanFirstMoment O) (hp : BooleanFirstMoment P) :
    BooleanFirstMoment (fun i => pairLex (O i) (P i)) := by
  intro L b hL f hb hf
  let π₁ := RingHom.fst A B
  let π₂ := RingHom.snd A B
  let G := f ∘ affineMap L b
  let M := L.map π₁
  let N := L.map π₂
  let c := π₁ ∘ b
  let d := π₂ ∘ b
  have hM : IsUnit M.det := determinant_map_unit π₁ L hL
  have hN : IsUnit N.det := determinant_map_unit π₂ L hL
  let U := affineBijection M c hM
  let V := affineBijection N d hN
  have he (x : I → A) (y : I → B) :
      affineMap L b (zipFactors x y) = zipFactors (U x) (V y) := by
    funext i
    exact Prod.ext (congrFun (affine_apply_hom π₁ L b (zipFactors x y)) i)
      (congrFun (affine_apply_hom π₂ L b (zipFactors x y)) i)
  have hHead (y : I → B) : headSlice G y = headSlice f (V y) ∘ affineMap M c := by
    funext x
    exact congrArg f (he x y)
  have hTail (x : I → A) : tailSlice G x = tailSlice f (U x) ∘ affineMap N d := by
    funext y
    exact congrArg f (he x y)
  have ha : (𝔼 y, degreeMoment 1 (headSlice f y)) ≤ 𝔼 y, degreeMoment 1 (headSlice G y) := by
    rw [← Fintype.expect_equiv V _ (fun y => degreeMoment 1 (headSlice f y)) (fun _ => rfl)]
    apply expect_le_expect
    intro y _
    rw [hHead]
    exact ho M c hM _ (fun _ => hb _) (ordered_lex_head O P f hf _)
  have ht : (𝔼 x, degreeMoment 1 (tailSlice f x)) ≤ 𝔼 x, degreeMoment 1 (tailSlice G x) := by
    rw [← Fintype.expect_equiv U _ (fun x => degreeMoment 1 (tailSlice f x)) (fun _ => rfl)]
    apply expect_le_expect
    intro x _
    rw [hTail]
    exact hp N d hN _ (fun _ => hb _) (ordered_lex_tail O P f hf _)
  rw [boolean_lex_splitMoment O P f hf hb]
  apply le_trans (b := splitMoment G)
  · exact add_le_add ha (div_le_div_of_nonneg_right ht (by positivity))
  · apply splitMoment_lower
    intro x x' i
    rw [hTail,hTail]
    exact coordinateLoss_affine_nonneg N d hN P _ _
      (ordered_lex_tail O P f hf _) (ordered_lex_tail O P f hf _) i

theorem local_pair_boolean_firstMoment [IsLocalRing A] [IsLocalRing B]
    (O : I → LinearOrder A) (P : I → LinearOrder B) (L : Matrix I I (A × B))
    (b : I → A × B) (hL : IsUnit L.det) (f : (I → A × B) → ℝ)
    (hb : BoolValued f) (hf : OrderedCoordinates (fun i => pairLex (O i) (P i)) f) :
    degreeMoment 1 f ≤ degreeMoment 1 (f ∘ affineMap L b) :=
  boolean_firstMoment_product O P (local_boolean_firstMoment O)
    (local_boolean_firstMoment P) L b hL f hb hf

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.boolean_firstMoment_transport
#print axioms Affine.FiniteAlphabet.boolean_firstMoment_product
#print axioms Affine.FiniteAlphabet.local_pair_boolean_firstMoment
