import Affine.LexMonotonicity
import Affine.SpectralInvariance

open scoped BigOperators Matrix
open Matrix

namespace Affine.FiniteAlphabet

universe u

variable {A B : Type*} [CommRing A] [CommRing B]

def swapSecondMatrixThree : Matrix (Fin 3) (Fin 3) (A × B) :=
  !![(1,0),(0,1),0; (0,1),(1,0),0; 0,0,1]

theorem swapSecondMatrixThree_det : IsUnit (swapSecondMatrixThree (A := A) (B := B)).det := by
  rw [swapSecondMatrixThree, Matrix.det_fin_three]
  apply isUnit_iff_exists_inv.mpr
  exact ⟨(1,-1),by ext <;> simp⟩

theorem swapSecondMatrixThree_apply (x : Fin 3 → A × B) :
    affineMap swapSecondMatrixThree 0 x =
      tripleVec ((x 0).1,(x 1).2) ((x 1).1,(x 0).2) (x 2) := by
  funext i
  fin_cases i <;> ext <;>
    simp [affineMap, swapSecondMatrixThree, dotProduct, Fin.sum_univ_three]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem lexSwitch_affine (hi lo : A) (b : B) :
    lexSwitch hi lo b 0 ∘ affineMap (swapSecondMatrixThree (A := A) (B := B)) 0 =
      lexSwitch hi lo b 1 := by
  funext x
  simp only [Function.comp_apply,swapSecondMatrixThree_apply,lexSwitch_apply,
    tripleVec_zero,tripleVec_two]
  have he : (fun i => (tripleVec ((x 0).1,(x 1).2) ((x 1).1,(x 0).2) (x 2) i).1) =
      fun i => (x i).1 := by funext i; fin_cases i <;> rfl
  rw [he]

def CommonLexProductOrder {R : Type u} [CommRing R] (ord : LinearOrder R) : Prop :=
  ∃ (X Y : Type u) (_ : CommRing X) (_ : CommRing Y) (_ : Nontrivial X) (_ : Nontrivial Y)
    (_ : LinearOrder X) (_ : LinearOrder Y) (e : R ≃+* X × Y),
    ord = @LinearOrder.lift' _ _ (inferInstanceAs (LinearOrder (X ×ₗ Y)))
      (fun x => toLex (e x)) (toLex.injective.comp e.injective)

/-- The lexicographic counterexample on the ring itself via the finite CRT. -/
theorem nonlocal_boolean_lex_counterexample {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] (hnl : ¬ IsLocalRing R) :
    ∃ (ord : LinearOrder R) (_ : CommonLexProductOrder ord)
      (L : Matrix (Fin 3) (Fin 3) R) (f : (Fin 3 → R) → ℝ),
      IsUnit L.det ∧ BoolValued f ∧ OrderedCoordinates (fun _ => ord) f ∧
      let g := f ∘ affineMap L 0
      BoolValued g ∧ OrderedCoordinates (fun _ => ord) g ∧
      ¬ CoordinateSymbolEquivalent f g ∧ degreeMoment 1 f = degreeMoment 1 g ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
      (∀ α : ℝ, 0 < α → α < 1 → degreeMoment α g < degreeMoment α f) := by
  classical
  obtain ⟨A,B,_,_,_,_,_,_,⟨e⟩⟩ := nonlocal_product_decomposition R hnl
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card B) := ⟨Fintype.card_ne_zero⟩
  let _ : LinearOrder A := LinearOrder.lift' a a.injective
  let _ : LinearOrder B := LinearOrder.lift' b b.injective
  let _ : Top A := ⟨a.symm ⊤⟩
  let _ : Bot A := ⟨a.symm ⊥⟩
  let _ : Top B := ⟨b.symm ⊤⟩
  let _ : OrderTop A := ⟨fun x => (show a x ≤ a (a.symm ⊤) by simp)⟩
  let _ : OrderBot A := ⟨fun x => (show a (a.symm ⊥) ≤ a x by simp)⟩
  let _ : OrderTop B := ⟨fun x => (show b x ≤ b (b.symm ⊤) by simp)⟩
  have ht : (⊤ : A) ≠ ⊥ := by
    intro h
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    exact hxy (le_antisymm (le_top.trans (h.symm ▸ bot_le)) (le_top.trans (h.symm ▸ bot_le)))
  let F := lexSwitch (⊤ : A) ⊥ (⊤ : B) 0
  let G := lexSwitch (⊤ : A) ⊥ (⊤ : B) 1
  let f (x : Fin 3 → R) := F (e.toEquiv ∘ x)
  let L := (swapSecondMatrixThree (A := A) (B := B)).map e.symm
  have hL : IsUnit L.det := by
    rw [show L.det = e.symm swapSecondMatrixThree.det from (e.symm.map_det _).symm]
    exact IsUnit.map e.symm.toRingHom swapSecondMatrixThree_det
  have hmap (x : Fin 3 → R) :
      e.toEquiv ∘ affineMap L 0 x = affineMap swapSecondMatrixThree 0 (e.toEquiv ∘ x) := by
    funext i
    simp [L, affineMap, mulVec, dotProduct, Function.comp_def]
  have hG : f ∘ affineMap L 0 = fun x => G (e.toEquiv ∘ x) := by
    funext x
    change F (e.toEquiv ∘ affineMap L 0 x) = _
    rw [hmap]
    exact congrFun (lexSwitch_affine (⊤ : A) ⊥ (⊤ : B)) (e.toEquiv ∘ x)
  let O := @LinearOrder.lift' _ _ (lexFactorOrder (A := A) (B := B)) e.toEquiv e.toEquiv.injective
  have horder : CommonLexProductOrder O := by
    exact ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,e,rfl⟩
  have hF := lexSwitch_common_priority (A := A) (B := B) 0 (Or.inl rfl)
  have hg := lexSwitch_common_priority (A := A) (B := B) 1 (Or.inr rfl)
  obtain ⟨hm,hn,hd⟩ := lexSwitch_comparisons (⊤ : A) ⊥ ht (⊤ : B)
  refine ⟨O,horder,L,f,hL,fun x => lexSwitch_bool _ _ _ _ _,
    ordered_alphabet_equiv e.toEquiv _ F hF,?_⟩
  dsimp only
  rw [hG]
  have hnoise (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
      resamplingNoise ρ f < resamplingNoise ρ (fun x => G (e.toEquiv ∘ x)) := by
    change resamplingNoise ρ (fun x => F (e.toEquiv ∘ x)) < _
    rw [resamplingNoise_alphabet_equiv, resamplingNoise_alphabet_equiv]
    exact hn ρ hρ hρ'
  refine ⟨fun x => lexSwitch_bool _ _ _ _ _,ordered_alphabet_equiv e.toEquiv _ G hg,?_,?_,hnoise,?_⟩
  · intro h
    exact (hnoise (1/2) (by norm_num) (by norm_num)).ne' (noise_symbol_equivalent h _)
  · change degreeMoment 1 (fun x => F (e.toEquiv ∘ x)) = _
    rw [degreeMoment_alphabet_equiv, degreeMoment_alphabet_equiv]
    exact hm
  · intro α ha ha'
    change _ < degreeMoment α (fun x => F (e.toEquiv ∘ x))
    rw [degreeMoment_alphabet_equiv, degreeMoment_alphabet_equiv]
    exact hd α ha ha'

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.nonlocal_boolean_lex_counterexample
