import Affine.FullEquality

open Finset Matrix
namespace Affine.FiniteAlphabet

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Field K]
set_option linter.unusedSectionVars false

/-- Take the rank in the observed order and return the native symbol at that rank. -/
noncomputable def rankIdentification (O P : LinearOrder K) : Equiv.Perm K :=
  (rankList P).symm.trans (rankList O)

namespace Full

theorem canonical_line (O P : I → LinearOrder K) (p : I → Equiv.Perm K)
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f)
    (hg : OrderedCoordinates P (f ∘ symbols p)) (i : I) (z : I → K) (a : K) :
    f (Function.update z i (p i a)) =
      f (Function.update z i (rankIdentification (O i) (P i) a)) := by
  let F (t : Rk K) := f (Function.update z i (rankList (O i) t))
  let e := ((rankList (P i)).trans (p i)).trans (rankList (O i)).symm
  have he (t : Rk K) : F (e t) =
      f (Function.update z i (p i (rankList (P i) t))) := by simp [F,e]
  have hF : Monotone F := fun _ _ huv => hf i _ (rankList_mono (O i) huv)
  let x (j : I) := (p j).symm (z j)
  have hsym (u : K) : symbols p (Function.update x i u) = Function.update z i (p i u) := by
    funext j
    by_cases h : j = i <;> simp [h,x,symbols]
  have hG : Monotone (F ∘ e) := by
    intro u v huv
    simp only [Function.comp_apply,he,← hsym]
    exact hg i x (rankList_mono (P i) huv)
  apply cut_ext
  intro c
  have h : (fun t => cut c (F (e t))) = fun t => cut c (F t) :=
    monotone_boolean_eq_mean _ _ ((cut_mono c).comp hG) ((cut_mono c).comp hF)
      (fun _ => cut_bool _ _) (fun _ => cut_bool _ _)
      (Fintype.expect_equiv e _ _ (fun _ => rfl))
  have h' := congrFun h ((rankList (P i)).symm a)
  simp only [he,Equiv.apply_symm_apply] at h'
  exact h'

theorem canonical_symbols (O P : I → LinearOrder K) (p : I → Equiv.Perm K)
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f)
    (hg : OrderedCoordinates P (f ∘ symbols p)) :
    f ∘ symbols p = f ∘ symbols (fun i => rankIdentification (O i) (P i)) := by
  funext x
  let r (i : I) := rankIdentification (O i) (P i)
  let z (S : Finset I) (i : I) := if i ∈ S then r i (x i) else p i (x i)
  have h (S : Finset I) : f (symbols p x) = f (z S) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : z ∅ = symbols p x := by funext i; simp [z,symbols]
      rw [he]
    | insert i S hi ih =>
      have ha : Function.update (z S) i (p i (x i)) = z S := by
        funext j; by_cases hj : j = i <;> simp [z,hj,hi]
      have hb : Function.update (z S) i (r i (x i)) = z (insert i S) := by
        funext j; by_cases hj : j = i <;> simp [z,hj]
      have he := canonical_line O P p f hf hg i (z S) (x i)
      rw [ha,show rankIdentification (O i) (P i) = r i from rfl,hb] at he
      exact ih.trans he
  have hu : z univ = symbols r x := by funext i; simp [z,symbols]
  exact (h univ).trans (congrArg f hu)

theorem reorder_monotone (P : I → LinearOrder K) (g : (I → K) → ℝ)
    (hg : OrderedCoordinates P g) (e : Equiv.Perm I) :
    OrderedCoordinates (P ∘ e) (g ∘ permuteCoordinates e.symm) := by
  intro i x a b hab
  have h (u : K) : permuteCoordinates e.symm (Function.update x i u) =
      Function.update (permuteCoordinates e.symm x) (e i) u := by
    funext j
    by_cases hj : j = e i
    · simp [hj,permuteCoordinates]
    · have hji : e.symm j ≠ i := fun he => hj (e.symm_apply_eq.mp he)
      simp [permuteCoordinates,hj,hji]
  simp only [Function.comp_apply,h]
  exact hg (e i) _ hab

end Full

theorem canonical_with_permutation (O P : I → LinearOrder K) (f g : (I → K) → ℝ)
    (hf : OrderedCoordinates O f) (hg : OrderedCoordinates P g)
    (e : Equiv.Perm I) (p : I → Equiv.Perm K)
    (hp : g = f ∘ symbols p ∘ permuteCoordinates e) :
    g =
      f ∘ symbols (fun i => rankIdentification (O i) (P (e i))) ∘ permuteCoordinates e := by
  have hinv : g ∘ permuteCoordinates e.symm = f ∘ symbols p := by
    rw [hp]
    funext x
    have he : permuteCoordinates e (permuteCoordinates e.symm x) = x := by
      funext k; simp [permuteCoordinates]
    simp only [Function.comp_apply,he]
  have hg' := Full.reorder_monotone P g hg e
  rw [hinv] at hg'
  have heq := Full.canonical_symbols O (P ∘ e) p f hf hg'
  rw [hp,← Function.comp_assoc,heq]
  rfl

theorem canonical_of_symbol_equivalent (O P : I → LinearOrder K) (f g : (I → K) → ℝ)
    (hf : OrderedCoordinates O f) (hg : OrderedCoordinates P g)
    (he : CoordinateSymbolEquivalent f g) :
    ∃ e : Equiv.Perm I, g =
      f ∘ symbols (fun i => rankIdentification (O i) (P (e i))) ∘ permuteCoordinates e := by
  obtain ⟨e,p,hp⟩ := he
  exact ⟨e,canonical_with_permutation O P f g hf hg e p hp⟩

/-- Both monotone functions use one global coordinate matching and canonical ranks. -/
theorem monotone_affine_canonical (L : Matrix I I K) (b : I → K) (hL : IsUnit L.det)
    (O P : I → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (f : (I → K) → ℝ) (hf : OrderedCoordinates O f)
    (hg : OrderedCoordinates P (f ∘ affineMap L b)) :
    ∃ e : Equiv.Perm I, f ∘ affineMap L b =
      f ∘ symbols (fun i => rankIdentification (O i) (P (e i))) ∘ permuteCoordinates e := by
  apply canonical_of_symbol_equivalent O P f _ hf hg
  apply (firstLevel_affine_eq_iff L b hL O hap f hf).mp
  apply le_antisymm (firstLevel_comparison L b hL O f hf)
  have h := firstLevel_comparison L⁻¹ (-(L⁻¹ *ᵥ b)) (invertible_inverse_unit L hL)
    P (f ∘ affineMap L b) hg
  have hu : (f ∘ affineMap L b) ∘ affineMap L⁻¹ (-(L⁻¹ *ᵥ b)) = f := by
    funext x; simp [affineMap_cancel L b hL]
  rwa [hu] at h

theorem monotone_affine_common_order (L : Matrix I I K) (b : I → K) (hL : IsUnit L.det)
    (O : LinearOrder K) (hap : TranslationAperiodic K O)
    (f : (I → K) → ℝ) (hf : OrderedCoordinates (fun _ => O) f)
    (hg : OrderedCoordinates (fun _ => O) (f ∘ affineMap L b)) :
    ∃ e : Equiv.Perm I, f ∘ affineMap L b = f ∘ permuteCoordinates e := by
  obtain ⟨e,he⟩ := monotone_affine_canonical L b hL _ _ (fun _ => hap) f hf hg
  refine ⟨e,?_⟩
  rw [he]
  funext x
  apply congrArg f
  funext i
  simp [symbols,rankIdentification]

theorem prime_monotone_affine_canonical {p : ℕ} [Fact p.Prime]
    (L : Matrix I I (ZMod p)) (b : I → ZMod p) (hL : IsUnit L.det)
    (O P : I → LinearOrder (ZMod p)) (f : (I → ZMod p) → ℝ)
    (hf : OrderedCoordinates O f) (hg : OrderedCoordinates P (f ∘ affineMap L b)) :
    ∃ e : Equiv.Perm I, f ∘ affineMap L b =
      f ∘ symbols (fun i => rankIdentification (O i) (P (e i))) ∘ permuteCoordinates e :=
  monotone_affine_canonical L b hL O P (fun _ => prime_order_aperiodic _) f hf hg

theorem prime_monotone_affine_common_order {p : ℕ} [Fact p.Prime]
    (L : Matrix I I (ZMod p)) (b : I → ZMod p) (hL : IsUnit L.det)
    (O : LinearOrder (ZMod p)) (f : (I → ZMod p) → ℝ)
    (hf : OrderedCoordinates (fun _ => O) f)
    (hg : OrderedCoordinates (fun _ => O) (f ∘ affineMap L b)) :
    ∃ e : Equiv.Perm I, f ∘ affineMap L b = f ∘ permuteCoordinates e :=
  monotone_affine_common_order L b hL O (prime_order_aperiodic _) f hf hg

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.canonical_of_symbol_equivalent
#print axioms Affine.FiniteAlphabet.monotone_affine_canonical
#print axioms Affine.FiniteAlphabet.prime_monotone_affine_canonical
#print axioms Affine.FiniteAlphabet.prime_monotone_affine_common_order
