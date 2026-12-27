import Affine.LexCRT
import Affine.LexBoundary

open Matrix Finset

namespace Affine.FiniteAlphabet.Full

/-- Use the original three-input switch with *prescribed* factor orders.
    No new enumeration may change either internal priority. -/
theorem three_ordered_pair {R A B : Type*} [CommRing R] [Fintype R]
    [CommRing A] [Fintype A] [Nontrivial A] [LinearOrder A]
    [CommRing B] [Fintype B] [Nontrivial B] [LinearOrder B]
    (e : R ≃+* A × B) (O : LinearOrder R)
    (ho : ∀ x y, @LE.le _ O.toLE x y → toLex (e x) ≤ toLex (e y)) :
    ∃ (L : Matrix (Fin 3) (Fin 3) R) (f : (Fin 3 → R) → ℝ),
      IsUnit L.det ∧ BoolValued f ∧ OrderedCoordinates (fun _ => O) f ∧
      let g := f ∘ affineMap L 0
      BoolValued g ∧ OrderedCoordinates (fun _ => O) g ∧
      ¬ CoordinateSymbolEquivalent f g ∧ degreeMoment 1 f = degreeMoment 1 g ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
      (∀ α : ℝ, 0 < α → α < 1 → degreeMoment α g < degreeMoment α f) := by
  classical
  let _ : Top A := ⟨univ.max' univ_nonempty⟩
  let _ : Bot A := ⟨univ.min' univ_nonempty⟩
  let _ : Top B := ⟨univ.max' univ_nonempty⟩
  let _ : OrderTop A := ⟨fun x => le_max' _ x (mem_univ x)⟩
  let _ : OrderBot A := ⟨fun x => min'_le _ x (mem_univ x)⟩
  let _ : OrderTop B := ⟨fun x => le_max' _ x (mem_univ x)⟩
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
  have hF := lexSwitch_common_priority (A := A) (B := B) 0 (Or.inl rfl)
  have hg := lexSwitch_common_priority (A := A) (B := B) 1 (Or.inr rfl)
  obtain ⟨hm,hn,hd⟩ := lexSwitch_comparisons (⊤ : A) ⊥ ht (⊤ : B)
  have hmono (H : (Fin 3 → A × B) → ℝ)
      (hH : OrderedCoordinates (fun _ => lexFactorOrder (A := A) (B := B)) H) :
      OrderedCoordinates (fun _ => O) (fun x => H (e.toEquiv ∘ x)) := by
    intro i x a b hab
    exact ordered_alphabet_equiv e.toEquiv _ H hH i x (ho _ _ hab)
  refine ⟨L,f,hL,fun x => lexSwitch_bool _ _ _ _ _,hmono F hF,?_⟩
  dsimp only
  rw [hG]
  have hnoise (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
      resamplingNoise ρ f < resamplingNoise ρ (fun x => G (e.toEquiv ∘ x)) := by
    change resamplingNoise ρ (fun x => F (e.toEquiv ∘ x)) < _
    rw [resamplingNoise_alphabet_equiv, resamplingNoise_alphabet_equiv]
    exact hn ρ hρ hρ'
  refine ⟨fun x => lexSwitch_bool _ _ _ _ _,hmono G hg,?_,?_,hnoise,?_⟩
  · intro h
    exact (hnoise (1/2) (by norm_num) (by norm_num)).ne' (noise_symbol_equivalent h _)
  · change degreeMoment 1 (fun x => F (e.toEquiv ∘ x)) = _
    rw [degreeMoment_alphabet_equiv, degreeMoment_alphabet_equiv]
    exact hm
  · intro α ha ha'
    change _ < degreeMoment α (fun x => F (e.toEquiv ∘ x))
    rw [degreeMoment_alphabet_equiv, degreeMoment_alphabet_equiv]
    exact hd α ha ha'

private theorem monotone_of_reflects_order {X Y : Type*} (O : LinearOrder X) (Q : LinearOrder Y) (e : X → Y)
    (he : ∀ x y, @LE.le _ Q.toLE (e x) (e y) → @LE.le _ O.toLE x y)
    (x y : X) (hxy : @LE.le _ O.toLE x y) : @LE.le _ Q.toLE (e x) (e y) := by
  let _ := O
  let _ := Q
  by_contra hn
  have heq := le_antisymm hxy (he y x (le_of_not_ge hn))
  exact hn (heq ▸ le_rfl)

theorem separate_min_mono {T : Type*} [LinearOrder T] [Fintype T]
    {C : T → Type*} [∀ t, CommRing (C t)] (P : ∀ t, LinearOrder (C t))
    (t : T) (ht : ∀ k, t ≤ k) (x y : ∀ k, C k)
    (h : @LE.le _ (factorLex P).toLE x y) :
    @LE.le _ (pairLex (P t) (factorLex (R := fun k : {k // k ≠ t} => C k.val)
      (fun k => P k.val))).toLE (separateFactor t C x) (separateFactor t C y) := by
  let O := factorLex P
  let Q := pairLex (P t) (factorLex (R := fun k : {k // k ≠ t} => C k.val)
    (fun k => P k.val))
  exact monotone_of_reflects_order O Q (separateFactor t C) (factorLex_separate_min P t ht) x y h

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.three_ordered_pair
#print axioms Affine.FiniteAlphabet.Full.separate_min_mono
