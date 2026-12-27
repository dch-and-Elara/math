import Affine.RealLexEnergy
import Affine.LexBoundary
import Affine.LexCRT

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

variable {A B : Type*} [Fintype A] [Fintype B]

theorem variance_pos_of_injective [Nontrivial A] (u : A → ℝ) (hu : Function.Injective u) :
    0 < uniformVariance u := by
  let m := 𝔼 a, u a
  have he : uniformVariance u = 𝔼 a, (u a - m)^2 := by
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      Fintype.expect_const,uniformVariance,m]
    ring
  rw [he]
  refine lt_of_le_of_ne (expect_nonneg fun _ _ => sq_nonneg _) ?_
  intro h
  have hz := (Fintype.expect_eq_zero_iff_of_nonneg (fun a => sq_nonneg (u a - m))).mp h.symm
  have hall (a : A) : u a = m := sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hz a))
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  exact hxy (hu ((hall x).trans (hall y).symm))

noncomputable def lexNumeral [LinearOrder A] (n : ℕ) (x : A) : ℝ :=
  ((n * ((Fintype.orderIsoFinOfCardEq A rfl).symm x).val : ℕ) : ℝ)

theorem lexNumeral_injective [LinearOrder A] {n : ℕ} (hn : 0 < n) :
    Function.Injective (lexNumeral (A := A) n) := by
  intro x y h
  apply (Fintype.orderIsoFinOfCardEq A rfl).symm.injective
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left hn (Nat.cast_injective (R := ℝ) h)

theorem rankProduct_ordered [LinearOrder A] [LinearOrder B] :
    OrderedCoordinates (fun _ => lexFactorOrder (A := A) (B := B))
      (rankProduct (lexNumeral (Fintype.card B)) (lexNumeral 1)) := by
  let H (x : A × B) := lexNumeral (Fintype.card B) x.1 + lexNumeral 1 x.2
  have hn (x : A × B) : 0 ≤ H x := by unfold H lexNumeral; positivity
  have hmono : @Monotone (A × B) ℝ lexFactorOrder.toPreorder _ H := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change toLex (a,b) ≤ toLex (c,d) at h
    let p := (Fintype.orderIsoFinOfCardEq A rfl).symm
    let q := (Fintype.orderIsoFinOfCardEq B rfl).symm
    change ((Fintype.card B * (p a).val : ℕ) : ℝ) + ((1 * (q b).val : ℕ) : ℝ) ≤
      ((Fintype.card B * (p c).val : ℕ) : ℝ) + ((1 * (q d).val : ℕ) : ℝ)
    rw [← Nat.cast_add,← Nat.cast_add,Nat.cast_le,one_mul,one_mul]
    rcases Prod.Lex.toLex_le_toLex.mp h with h|⟨h,h'⟩
    · have hp : (p a).val + 1 ≤ (p c).val := p.strictMono h
      have hmul := Nat.mul_le_mul_left (Fintype.card B) hp
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact (Nat.add_le_add_left (q b).isLt.le _).trans (hmul.trans (Nat.le_add_right _ _))
    · change a = c at h
      rw [h]
      exact Nat.add_le_add_left (q.monotone h') _
  intro i x u v huv
  change H (Function.update x i u 0) * H (Function.update x i u 1) ≤
    H (Function.update x i v 0) * H (Function.update x i v 1)
  fin_cases i
  · simpa using mul_le_mul_of_nonneg_right (hmono huv) (hn (x 1))
  · simpa using mul_le_mul_of_nonneg_left (hmono huv) (hn (x 0))

/-- A common order witnessing the Boolean comparison, obtained from local factors. -/
theorem exists_common_boolean_order (R : Type*) [CommRing R] [Fintype R]
    (I : Type*) [DecidableEq I] [Fintype I] :
    ∃ O : LinearOrder R, BooleanFirstMoment (I := I) (fun _ => O) := by
  classical
  obtain ⟨T,_,C,_,_,_,e,h⟩ := finite_ring_crt_firstMoment R I
  let priority : LinearOrder T := linearOrderOfSTO WellOrderingRel
  let O (t : T) : LinearOrder (C t) := linearOrderOfSTO WellOrderingRel
  exact ⟨_,h priority (fun _ => O)⟩

/-- With the same lexicographic order on both coordinates, real monotonicity
    alone does not imply the first-moment inequality. -/
theorem nonlocal_real_lex_sharp {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] (hnl : ¬ IsLocalRing R) :
    ∃ (ord : LinearOrder R) (_ : CommonLexProductOrder ord)
      (L : Matrix (Fin 2) (Fin 2) R) (f : (Fin 2 → R) → ℝ),
      BooleanFirstMoment (I := Fin 2) (fun _ => ord) ∧ ¬ BoolValued f ∧
      IsUnit L.det ∧ (∀ x, 0 ≤ f x) ∧ OrderedCoordinates (fun _ => ord) f ∧
      let g := f ∘ affineMap L 0
      ¬ CoordinateSymbolEquivalent f g ∧ degreeMoment 1 g < degreeMoment 1 f ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
      (∀ α : ℝ, 0 < α → degreeMoment α g < degreeMoment α f) := by
  classical
  obtain ⟨A,B,_,_,_,_,_,_,⟨e⟩⟩ := nonlocal_product_decomposition R hnl
  obtain ⟨oa,ha⟩ := exists_common_boolean_order A (Fin 2)
  obtain ⟨ob,hb⟩ := exists_common_boolean_order B (Fin 2)
  let _ : LinearOrder A := oa
  let _ : LinearOrder B := ob
  let u := lexNumeral (A := A) (Fintype.card B)
  let v := lexNumeral (A := B) 1
  let F := rankProduct u v
  let G := F ∘ swapSecond
  let f (x : Fin 2 → R) := F (e.toEquiv ∘ x)
  let L := (swapSecondMatrix (A := A) (B := B)).map e.symm
  have hL : IsUnit L.det := by
    rw [show L.det = e.symm swapSecondMatrix.det from (e.symm.map_det _).symm]
    exact IsUnit.map e.symm.toRingHom swapSecondMatrix_det
  have hmap (x : Fin 2 → R) : e.toEquiv ∘ affineMap L 0 x = swapSecond (e.toEquiv ∘ x) := by
    rw [← swapSecondMatrix_apply]
    funext i
    simp [L, affineMap, mulVec, dotProduct, Function.comp_def]
  have hG : f ∘ affineMap L 0 = fun x => G (e.toEquiv ∘ x) := by
    funext x
    change F (e.toEquiv ∘ affineMap L 0 x) = _
    rw [hmap]; rfl
  let O := @LinearOrder.lift' _ _ (lexFactorOrder (A := A) (B := B)) e.toEquiv e.toEquiv.injective
  have ho : CommonLexProductOrder O :=
    ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,e,rfl⟩
  have hu := variance_pos_of_injective u (lexNumeral_injective Fintype.card_pos)
  have hv := variance_pos_of_injective v (lexNumeral_injective Nat.one_pos)
  have hd : 0 < 2 * uniformVariance u * uniformVariance v := by positivity
  obtain ⟨hn,hm⟩ := rankProduct_differences u v
  have hnoise (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
      resamplingNoise ρ f < resamplingNoise ρ (f ∘ affineMap L 0) := by
    rw [hG]
    change resamplingNoise ρ (fun x => F (e.toEquiv ∘ x)) < _
    rw [resamplingNoise_alphabet_equiv,resamplingNoise_alphabet_equiv]
    apply sub_pos.mp
    rw [hn,show ρ - ρ^2 = ρ * (1-ρ) by ring]
    exact mul_pos (mul_pos hρ (sub_pos.mpr hρ')) hd
  have hmom (α : ℝ) (ha : 0 < α) :
      degreeMoment α (f ∘ affineMap L 0) < degreeMoment α f := by
    rw [hG]
    change _ < degreeMoment α (fun x => F (e.toEquiv ∘ x))
    rw [degreeMoment_alphabet_equiv,degreeMoment_alphabet_equiv]
    apply sub_pos.mp
    rw [hm]
    exact mul_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)) hd
  have hBool : BooleanFirstMoment (I := Fin 2) (fun _ => O) := by
    apply boolean_firstMoment_transport e _ _ _ (boolean_firstMoment_product _ _ ha hb)
    intro i x y hxy
    change @LE.le _ (pairLex oa ob).toLE (e (e.symm x)) (e (e.symm y))
    rwa [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  have hF : OrderedCoordinates (fun _ => O) f :=
    ordered_alphabet_equiv e.toEquiv _ F rankProduct_ordered
  have hreal : ¬ BoolValued f := fun h => (hmom 1 one_pos).not_ge (hBool L 0 hL f h hF)
  refine ⟨O,ho,L,f,hBool,hreal,hL,?_,hF,
    ?_,hmom 1 one_pos,hnoise,hmom⟩
  · intro x
    unfold f F rankProduct u v lexNumeral
    positivity
  · intro he
    exact (hnoise (1/2) (by norm_num) (by norm_num)).ne' (noise_symbol_equivalent he _)

theorem nonlocal_real_lex_counterexample {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] (hnl : ¬ IsLocalRing R) :
    ∃ (ord : LinearOrder R) (_ : CommonLexProductOrder ord)
      (L : Matrix (Fin 2) (Fin 2) R) (f : (Fin 2 → R) → ℝ),
      IsUnit L.det ∧ (∀ x, 0 ≤ f x) ∧ OrderedCoordinates (fun _ => ord) f ∧
      let g := f ∘ affineMap L 0
      ¬ CoordinateSymbolEquivalent f g ∧ degreeMoment 1 g < degreeMoment 1 f ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → resamplingNoise ρ f < resamplingNoise ρ g) ∧
      (∀ α : ℝ, 0 < α → degreeMoment α g < degreeMoment α f) := by
  obtain ⟨ord,ho,L,f,_,_,h⟩ := nonlocal_real_lex_sharp hnl
  exact ⟨ord,ho,L,f,h⟩

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.rankProduct_ordered
#print axioms Affine.FiniteAlphabet.nonlocal_real_lex_counterexample
#print axioms Affine.FiniteAlphabet.nonlocal_real_lex_sharp
