import Affine.Noise

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem singleton_reveal (i : ι) (f : Cube ι → ℝ) :
    revealEval {i} f (fun t => t ^ 2) = (𝔼 x, f x) ^ 2 + walshCoeff f {i} ^ 2 := by
  rw [reveal_parseval]
  have he (S : Finset ι) : S ⊆ {i} ↔ S = ∅ ∨ S = {i} := by
    rw [subset_singleton_iff]
  simp_rw [he]
  have h (S : Finset ι) :
      (if S = ∅ ∨ S = {i} then walshCoeff f S ^ 2 else 0) =
        (if S = ∅ then walshCoeff f ∅ ^ 2 else 0) +
        (if S = {i} then walshCoeff f {i} ^ 2 else 0) := by
    by_cases h₁ : S = ∅
    · subst S; simp
    · by_cases h₂ : S = {i}
      · simp [h₂]
      · simp [h₁, h₂]
  simp_rw [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  simp [walshCoeff]

theorem corr_singleton (i : ι) (f : Cube ι → ℝ) :
    corr f (fun x => x i) = Fintype.card (Cube ι) * walshCoeff f {i} := by
  unfold walshCoeff
  rw [Fintype.expect_eq_sum_div_card]
  simp only [walsh_singleton]
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold corr
  field_simp

noncomputable def singletonMatch (E : Equiv.Perm (Finset ι))
    (hE : ∀ S, (E S).card = S.card) : Equiv.Perm ι := by
  classical
  let h (i : ι) : ∃ j, E {i} = {j} := card_eq_one.mp (by rw [hE, card_singleton])
  let f (i : ι) := Classical.choose (h i)
  have hinj : Function.Injective f := by
    intro i j he
    have hi := Classical.choose_spec (h i)
    have hj := Classical.choose_spec (h j)
    exact singleton_inj.mp (E.injective (hi.trans ((congrArg singleton he).trans hj.symm)))
  exact Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem singletonMatch_eq (E : Equiv.Perm (Finset ι)) (hE : ∀ S, (E S).card = S.card)
    (i : ι) : E {i} = {singletonMatch E hE i} := by
  classical
  exact Classical.choose_spec (card_eq_one.mp (show (E {i}).card = 1 by rw [hE, card_singleton]))

theorem levelOne_eq_of_noise_eq (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b)) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (he : noise ρ g = noise ρ (g ∘ affine A b)) :
    levelOne g = levelOne (g ∘ affine A b) := by
  let e := singletonMatch (allMatch A hA) (allMatch_card A hA)
  have hm : (𝔼 x, (g ∘ affine A b) x) = 𝔼 x, g x :=
    Fintype.expect_equiv (affineEquiv A b hA) _ _ (fun _ => rfl)
  unfold levelOne
  rw [← Equiv.sum_comp e (fun j => (corr (g ∘ affine A b) (fun x => x j)) ^ 2)]
  apply sum_congr rfl
  intro i _
  have h := matched_reveals_eq_of_noise_eq A b hA g hf ρ hρ hρ' he {i}
  rw [singletonMatch_eq (allMatch A hA) (allMatch_card A hA), singleton_reveal,
    singleton_reveal, hm, add_right_inj] at h
  change walshCoeff g {i} ^ 2 = walshCoeff (g ∘ affine A b) {e i} ^ 2 at h
  simp only [corr_singleton, mul_pow, h]

def translate (d : Cube ι) : Equiv.Perm (Cube ι) where
  toFun x := x + d
  invFun x := x + d
  left_inv x := by funext i; simp [add_assoc]
  right_inv x := by funext i; simp [add_assoc]

theorem corr_translate (g : Cube ι → ℝ) (d : Cube ι) (i : ι) :
    corr (g ∘ translate d) (fun x => x i) =
      if d i = 0 then corr g (fun x => x i) else -corr g (fun x => x i) := by
  unfold corr
  have ht := Equiv.sum_comp (translate d) (fun x => g x * sign ((translate d x) i))
  change (∑ x, g (translate d x) * sign ((translate d (translate d x)) i)) = _ at ht
  have hcancel (x : Cube ι) : translate d (translate d x) = x := (translate d).left_inv x
  simp only [hcancel] at ht
  change (∑ x, g (translate d x) * sign (x i)) = _
  rw [ht]
  rcases bit_cases (d i) with h | h
  · simp [translate, h]
  · simp [translate, h, mul_neg, sum_neg_distrib]

theorem levelOne_translate (g : Cube ι → ℝ) (d : Cube ι) :
    levelOne (g ∘ translate d) = levelOne g := by
  unfold levelOne
  apply sum_congr rfl
  intro i _
  rw [corr_translate]
  split_ifs <;> simp

theorem corr_coord (g : Cube ι → ℝ) (e : Equiv.Perm ι) (i : ι) :
    corr (g ∘ coord e) (fun x => x i) = corr g (fun x => x (e.symm i)) := by
  refine Eq.trans ?_ (Equiv.sum_comp (coord e) (fun x => g x * sign (x (e.symm i))))
  ·
    unfold corr
    apply sum_congr rfl
    intro x _
    change g (coord e x) * sign (x i) = g (coord e x) * sign (x (e (e.symm i)))
    rw [e.apply_symm_apply]

theorem levelOne_coord (g : Cube ι → ℝ) (e : Equiv.Perm ι) :
    levelOne (g ∘ coord e) = levelOne g := by
  unfold levelOne
  simp_rw [corr_coord]
  exact Equiv.sum_comp e.symm (fun i => corr g (fun x => x i) ^ 2)

def SignedEquivalent (f g : Cube ι → ℝ) : Prop :=
  ∃ (e : Equiv.Perm ι) (d : Cube ι), g = (f ∘ coord e) ∘ translate d

theorem signed_of_levelOne_eq (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b))
    (he : levelOne g = levelOne (g ∘ affine A b)) :
    SignedEquivalent (g ∘ affine A b) g := by
  classical
  let f := g ∘ affine A b
  let d : Cube ι := fun i => if corr g (fun x => x i) < 0 then 1 else 0
  let g' := g ∘ translate d
  have hp (i : ι) : 0 ≤ corr g' (fun x => x i) := by
    rw [corr_translate]
    by_cases h : corr g (fun x => x i) < 0
    · simp [d, h, h.le]
    · simpa [d, h] using le_of_not_gt h
  have hcomp : g' ∘ affine A (b + d) = f := by
    funext x
    change g ((A *ᵥ x + (b + d)) + d) = g (A *ᵥ x + b)
    simp [add_assoc]
    have hh : d + d = 0 := by funext i; simp
    rw [hh, add_zero]
  obtain ⟨e, he'⟩ := support_matching A hA
  let P := A.submatrix id e
  have hP : P.det ≠ 0 := permute_columns_det_ne_zero A e hA
  have hnorm : g' ∘ affine P (b + d) = f ∘ coord e.symm := by
    funext x
    change g' (affine P (b + d) x) = f (coord e.symm x)
    rw [affine_permute_columns, ← hcomp]
    rfl
  have hlev : levelOne g' = levelOne (g' ∘ affine P (b + d)) := by
    rw [levelOne_translate, hnorm, levelOne_coord]
    exact he
  have hfix := diagonal_fixed_of_levelOne_eq P (b + d) hP he' g' hp
    (hnorm ▸ increasing_coord hf e.symm) hlev
  rw [hnorm] at hfix
  refine ⟨e.symm, d, ?_⟩
  rw [hfix]
  funext x
  exact congrArg g ((translate d).left_inv x).symm

noncomputable def phase (d : Cube ι) (S : Finset ι) : ℝ :=
  ∏ i ∈ S, if d i = 0 then 1 else (-1 : ℝ)

theorem phase_sq (d : Cube ι) (S : Finset ι) : phase d S ^ 2 = 1 := by
  rw [phase, pow_two, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rcases bit_cases (d i) with h | h <;> simp [h]

theorem walsh_translate (d : Cube ι) (S : Finset ι) (x : Cube ι) :
    walsh S (translate d x) = phase d S * walsh S x := by
  rw [walsh, walsh, phase, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases bit_cases (d i) with h | h <;> simp [translate, h]

theorem coeff_translate (g : Cube ι → ℝ) (d : Cube ι) (S : Finset ι) :
    walshCoeff (g ∘ translate d) S = phase d S * walshCoeff g S := by
  have h := Fintype.expect_equiv (translate d)
    (fun x => g (translate d x) * walsh S x) (fun x => g x * walsh S (translate d x))
    (fun x => by rw [show translate d (translate d x) = x from (translate d).left_inv x])
  change walshCoeff (g ∘ translate d) S = _ at h
  rw [h]
  unfold walshCoeff
  rw [mul_expect]
  apply expect_congr rfl
  intro x _
  rw [walsh_translate]
  ring

theorem noise_translate (ρ : ℝ) (g : Cube ι → ℝ) (d : Cube ι) :
    noise ρ (g ∘ translate d) = noise ρ g := by
  simp [noise, coeff_translate, mul_pow, phase_sq]

theorem walsh_coord (e : Equiv.Perm ι) (S : Finset ι) (x : Cube ι) :
    walsh S (coord e x) = walsh (e.finsetCongr S) x := by
  simp [walsh, Equiv.finsetCongr_apply, prod_map, coord]

theorem coeff_coord (g : Cube ι → ℝ) (e : Equiv.Perm ι) (S : Finset ι) :
    walshCoeff (g ∘ coord e) S = walshCoeff g (e.symm.finsetCongr S) := by
  apply Fintype.expect_equiv (coord e)
  intro x
  rw [walsh_coord]
  have h : e.finsetCongr (e.symm.finsetCongr S) = S :=
    (e.finsetCongr).apply_symm_apply S
  rw [h]
  rfl

theorem noise_coord (ρ : ℝ) (g : Cube ι → ℝ) (e : Equiv.Perm ι) :
    noise ρ (g ∘ coord e) = noise ρ g := by
  unfold noise
  simp_rw [coeff_coord]
  simpa [Equiv.finsetCongr_apply] using Equiv.sum_comp (e.symm.finsetCongr)
    (fun S => ρ ^ S.card * walshCoeff g S ^ 2)

theorem levelOne_signed {f g : Cube ι → ℝ} (h : SignedEquivalent f g) :
    levelOne g = levelOne f := by
  obtain ⟨e, d, rfl⟩ := h
  rw [levelOne_translate, levelOne_coord]

theorem noise_signed {f g : Cube ι → ℝ} (h : SignedEquivalent f g) (ρ : ℝ) :
    noise ρ g = noise ρ f := by
  obtain ⟨e, d, rfl⟩ := h
  rw [noise_translate, noise_coord]

/-- First-level rigidity on the binary alphabet, including both directions. -/
theorem levelOne_affine_eq_iff (L : Matrix ι ι Bit) (b : Cube ι) (hL : L.det ≠ 0)
    (f : Cube ι → ℝ) (hf : IsIncreasing f) :
    levelOne (f ∘ affine L b) = levelOne f ↔ SignedEquivalent f (f ∘ affine L b) := by
  refine ⟨?_, levelOne_signed⟩
  intro he
  have h : (f ∘ affine L b) ∘ affine L⁻¹ (inverseOffset L b) = f := by
    funext x
    simp [affine_cancel L b hL]
  have hp := signed_of_levelOne_eq L⁻¹ (inverseOffset L b) (affine_inverse_det L hL)
    (f ∘ affine L b) (by rw [h]; exact hf) (by rwa [h])
  rwa [h] at hp

/-- The interior equality clause of manuscript 2246, Theorem 1. -/
theorem noise_eq_iff_signed (L : Matrix ι ι Bit) (b : Cube ι) (hL : L.det ≠ 0)
    (f : Cube ι → ℝ) (hf : IsIncreasing f) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    noise ρ (f ∘ affine L b) = noise ρ f ↔ SignedEquivalent f (f ∘ affine L b) := by
  refine ⟨?_, fun h => noise_signed h ρ⟩
  intro he
  have h : (f ∘ affine L b) ∘ affine L⁻¹ (inverseOffset L b) = f := by
    funext x
    simp [affine_cancel L b hL]
  apply (levelOne_affine_eq_iff L b hL f hf).mp
  have hp := levelOne_eq_of_noise_eq L⁻¹ (inverseOffset L b) (affine_inverse_det L hL)
    (f ∘ affine L b) (by rw [h]; exact hf) ρ hρ hρ' (by rwa [h])
  rwa [h] at hp

#print axioms levelOne_affine_eq_iff
#print axioms noise_eq_iff_signed

end Affine


