import Affine.RingBoundary
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.ZMod.LocalRing

open scoped BigOperators Matrix
open Finset Matrix

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

universe u

private def splitPiAdd {I : Type*} {M : I → Type*} [∀ i, Add (M i)]
    (p : I → Prop) [DecidablePred p] :
    (∀ i, M i) ≃+ (∀ i : Subtype p, M i) × (∀ i : {i // ¬p i}, M i) :=
  ⟨Equiv.piEquivPiSubtypeProd p M,fun _ _ => rfl⟩

private def pointwiseAddCongr {I G H : Type*} [Add G] [Add H] (e : G ≃+ H) :
    (I → G) ≃+ (I → H) :=
  ⟨Equiv.piCongrRight fun _ => e.toEquiv,fun x y => funext fun i => e.map_add (x i) (y i)⟩

def CyclicPrimePower (G : Type*) [AddCommGroup G] : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ Nonempty (G ≃+ ZMod (p ^ k))

theorem additive_prime_power_or_product (G : Type u) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    CyclicPrimePower G ∨
      ∃ (A B : Type) (_ : AddCommGroup A) (_ : AddCommGroup B) (_ : Fintype A) (_ : Fintype B)
        (_ : Nontrivial A) (_ : Nontrivial B), Nonempty (G ≃+ A × B) := by
  classical
  obtain ⟨I,_,p,hp,k,⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let P := {i : I // k i ≠ 0}
  let F (i : I) := ZMod (p i ^ k i)
  let _ (i : I) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let _ (i : I) : Fintype (F i) := inferInstanceAs (Fintype (ZMod _))
  let M (i : P) := F i
  let _ (i : P) : Nontrivial (M i) := by
    have h : 1 < p i ^ k i := one_lt_pow₀ (hp i).one_lt i.property
    change Nontrivial (ZMod (p i ^ k i))
    exact ZMod.nontrivial_iff.mpr (ne_of_gt h)
  let N (i : {i : I // ¬ k i ≠ 0}) := F i
  let _ (i : {i : I // ¬ k i ≠ 0}) : Subsingleton (N i) := by
    change Subsingleton (ZMod (p i ^ k i))
    rw [not_ne_iff.mp i.property, pow_zero]
    infer_instance
  let _ : Unique (∀ i : {i : I // ¬ k i ≠ 0}, N i) := uniqueOfSubsingleton 0
  let e : G ≃+ ∀ i : P, M i :=
    f.trans ((DirectSum.addEquivProd F).trans ((splitPiAdd (fun i => k i ≠ 0)).trans
      (AddEquiv.prodComm.trans AddEquiv.uniqueProd)))
  have hP : Nonempty P := by
    by_contra h
    let _ : IsEmpty P := not_nonempty_iff.mp h
    exact (not_subsingleton G) ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
  by_cases hsub : Subsingleton P
  · obtain ⟨i⟩ := hP
    let _ : Unique P := uniqueOfSubsingleton i
    have he : Nonempty (G ≃+ ZMod (p i ^ k i)) := ⟨e.trans (AddEquiv.piUnique _)⟩
    exact Or.inl ⟨p i,k i,hp i,Nat.pos_of_ne_zero i.property,he⟩
  · let _ : Nontrivial P := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨i,j,hij⟩ := exists_pair_ne P
    let A := ∀ l : {l : P // l = i}, M l
    let B := ∀ l : {l : P // l ≠ i}, M l
    let _ : Inhabited {l : P // l = i} := ⟨⟨i,rfl⟩⟩
    let _ : Inhabited {l : P // l ≠ i} := ⟨⟨j,Ne.symm hij⟩⟩
    exact Or.inr ⟨A,B,inferInstance,inferInstance,Fintype.ofFinite _,Fintype.ofFinite _,
      Pi.nontrivial,Pi.nontrivial,⟨e.trans (splitPiAdd (· = i))⟩⟩

private theorem addHom_zmod_smul {n : ℕ} [NeZero n] {I : Type*} (T : (I → ZMod n) →+ (I → ZMod n))
    (a : ZMod n) (x : I → ZMod n) : T (a • x) = a • T x := by
  have he (y : I → ZMod n) : a • y = a.val • y := by
    funext i
    simp [nsmul_eq_mul]
  simp only [he, map_nsmul]

private noncomputable def additiveMatrix {n : ℕ} {I : Type*} [DecidableEq I]
    (T : (I → ZMod n) →+ (I → ZMod n)) : Matrix I I (ZMod n) :=
  fun i j => T (Pi.single j 1) i

private theorem additiveMatrix_apply {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]
    (T : (I → ZMod n) →+ (I → ZMod n)) (x : I → ZMod n) :
    additiveMatrix T *ᵥ x = T x := by
  have hx : (∑ j, x j • (Pi.single j 1 : I → ZMod n)) = x := by
    funext i
    simp [Pi.single_apply, mul_ite]
  conv_rhs => rw [← hx]
  simp only [map_sum, addHom_zmod_smul]
  funext i
  simp [additiveMatrix, mulVec, dotProduct, mul_comm]

theorem additive_aut_zmod_is_matrix {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]
    (T : (I → ZMod n) ≃+ (I → ZMod n)) :
    ∃ L : Matrix I I (ZMod n), IsUnit L.det ∧ ∀ x, affineMap L 0 x = T x := by
  let L := additiveMatrix T.toAddMonoidHom
  let K := additiveMatrix T.symm.toAddMonoidHom
  have e : L * K = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, additiveMatrix_apply, additiveMatrix_apply, one_mulVec]
    exact T.apply_symm_apply x
  exact ⟨L, Matrix.isUnit_det_of_right_inverse e, fun x => by
    simpa [L, affineMap] using additiveMatrix_apply T.toAddMonoidHom x⟩

def AdditiveComparison (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [LinearOrder I]
    (T : (I → G) ≃+ (I → G)) (ord : I → LinearOrder G) (f : (I → G) → ℝ),
    OrderedCoordinates ord f →
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → resamplingNoise ρ (f ∘ T) ≤ resamplingNoise ρ f) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → degreeMoment α f ≤ degreeMoment α (f ∘ T)) ∧
    RevealLe (f ∘ T) f

theorem additive_prime_power_comparison {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : CyclicPrimePower G) : AdditiveComparison G := by
  classical
  obtain ⟨p,k,hp,hk,⟨e⟩⟩ := hG
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro I _ _ _ T ord f hf
  let E : (I → G) ≃+ (I → ZMod (p^k)) := pointwiseAddCongr e
  let Z := E.symm.trans (T.trans E)
  obtain ⟨L,hL,hZ⟩ := additive_aut_zmod_is_matrix Z
  let F (z : I → ZMod (p^k)) := f (e.symm ∘ z)
  have hF := ordered_alphabet_equiv e.symm.toEquiv ord f hf
  have h (x : I → G) : (F ∘ affineMap L 0) (e ∘ x) = (f ∘ T) x := by
    change F (affineMap L 0 (E x)) = f (T x)
    rw [hZ]
    simp [Z, F, E, pointwiseAddCongr, Function.comp_def]
  have hf' : (fun x : I → G => F (e.toEquiv ∘ x)) = f := by
    funext x
    simp [F,Function.comp_def]
  have hg' : (fun x : I → G => (F ∘ affineMap L 0) (e.toEquiv ∘ x)) = f ∘ T := funext h
  refine ⟨?_,?_,?_⟩
  · intro ρ hρ hρ'
    rw [← hg', ← hf', resamplingNoise_alphabet_equiv e.toEquiv,
      resamplingNoise_alphabet_equiv e.toEquiv]
    exact local_resampling_noise L 0 hL _ F hF ρ hρ hρ'
  · intro α hα hα'
    rw [← hg', ← hf', degreeMoment_alphabet_equiv e.toEquiv, degreeMoment_alphabet_equiv e.toEquiv]
    exact local_degree_moment L 0 hL _ F hF hα hα'
  · rw [← hg', ← hf', revealLe_alphabet_equiv e.toEquiv]
    exact local_revealLe L 0 hL _ F hF

theorem additive_product_counterexample {G A B : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup A] [Fintype A] [Nontrivial A] [AddCommGroup B] [Fintype B] [Nontrivial B]
    (e : G ≃+ A × B) : ¬ AdditiveComparison G := by
  classical
  intro h
  let a := pointIndicator (0 : A)
  let b := pointIndicator (0 : B)
  let E : (Fin 2 → G) ≃+ (Fin 2 → A × B) := pointwiseAddCongr e
  let T := E.trans (swapSecondAddEquiv.trans E.symm)
  let f (x : Fin 2 → G) := splitProduct a b (e ∘ x)
  obtain ⟨hf,_⟩ := split_joined_monotone a b (pointIndicator_bool _) (pointIndicator_bool _)
  have h' := (h (Fin 2) T _ f (ordered_alphabet_equiv e.toEquiv _ _ hf)).1
    (1/2 : ℝ) (by norm_num) (by norm_num)
  have he : f ∘ T = fun x => joinedProduct a b (e ∘ x) := by
    funext x
    change splitProduct a b (E (T x)) = _
    simp only [T, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    rfl
  rw [he] at h'
  change resamplingNoise _ (fun x => joinedProduct a b (e.toEquiv ∘ x)) ≤
    resamplingNoise _ (fun x => splitProduct a b (e.toEquiv ∘ x)) at h'
  rw [resamplingNoise_alphabet_equiv, resamplingNoise_alphabet_equiv] at h'
  exact not_lt_of_ge h' ((split_joined_strict a b (pointIndicator_variance_pos _)
    (pointIndicator_variance_pos _)).1 _ (by norm_num) (by norm_num))

theorem additive_comparison_iff {G : Type*} [AddCommGroup G] [Fintype G] [Nontrivial G] :
    AdditiveComparison G ↔ CyclicPrimePower G := by
  refine ⟨fun h => ?_,additive_prime_power_comparison⟩
  rcases additive_prime_power_or_product G with h'|⟨A,B,_,_,_,_,_,_,⟨e⟩⟩
  · exact h'
  · exact (additive_product_counterexample e h).elim

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.additive_comparison_iff
