import Affine.Hoeffding
import Affine.Equality

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Lists
variable {α ω : Type*} [Fintype α] [Fintype ω] [LinearOrder α]

theorem rearrange_square_alignment (F : ω → α → ℝ) (hF : ∀ w, Monotone (F w))
    (e : ω → Equiv.Perm α)
    (he : (𝔼 a, (𝔼 w, F w (e w a)) ^ 2) = 𝔼 a, (𝔼 w, F w a) ^ 2) :
    ∀ {a b}, (𝔼 w, F w (e w a)) ≤ (𝔼 w, F w (e w b)) →
      ∀ w, F w (e w a) ≤ F w (e w b) := by
  let D (w w' : ω) :=
    (𝔼 a, F w a * F w' a) - (𝔼 a, F w (e w a) * F w' (e w' a))
  have permute (w w' : ω) : (𝔼 a, F w (e w a) * F w' (e w' a)) =
      𝔼 a, F w a * F w' (e w' ((e w).symm a)) :=
    Fintype.expect_equiv (e w) _ _ (fun a => by simp)
  have hD (w w' : ω) : 0 ≤ D w w' := by
    unfold D
    rw [permute]
    exact sub_nonneg.mpr (mean_rearrange_mul _ _ (hF w) (hF w') ((e w).symm.trans (e w')))
  have hz : (𝔼 w, 𝔼 w', D w w') = 0 := by
    unfold D
    simp only [expect_sub_distrib]
    simp_rw [expect_comm (univ : Finset ω) (univ : Finset α)]
    simp_rw [← expect_mul_expect, ← pow_two]
    exact sub_eq_zero.mpr he.symm
  have hDzero (w w' : ω) : D w w' = 0 := by
    have h₁ := (Fintype.expect_eq_zero_iff_of_nonneg
      (f := fun w => 𝔼 w', D w w') (fun w => expect_nonneg (fun w' _ => hD w w'))).mp hz
    have h₂ : (𝔼 v, D w v) = 0 := congrFun h₁ w
    have h₃ := (Fintype.expect_eq_zero_iff_of_nonneg (hD w)).mp h₂
    exact congrFun h₃ w'
  have hvary (w w' : ω) :
      Monovary (fun a => F w (e w a)) (fun a => F w' (e w' a)) := by
    have h := sub_eq_zero.mp (hDzero w w')
    rw [permute, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card] at h
    classical
    cases isEmpty_or_nonempty α
    · intro a; exact isEmptyElim a
    have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
    have hsum := (div_left_inj₀ hcard).mp h.symm
    have hm := ((hF w).monovary (hF w')).sum_mul_comp_perm_eq_sum_mul_iff
      (σ := (e w).symm.trans (e w'))
    have hm' := hm.mp hsum
    intro a b hab
    simpa using hm' (i := e w a) (j := e w b) (by simpa using hab)
  intro a b hab w
  by_contra! h
  have hle (w' : ω) : F w' (e w' b) ≤ F w' (e w' a) :=
    (hvary w w').symm h
  have hs : 0 ≤ fun w' => (F w' (e w' a) - F w' (e w' b)) :=
    fun w' => sub_nonneg.mpr (hle w')
  have hzero : (𝔼 w', (F w' (e w' a) - F w' (e w' b))) = 0 := by
    apply le_antisymm
    · rw [expect_sub_distrib]
      exact sub_nonpos.mpr hab
    · exact expect_nonneg (fun w' _ => hs w')
  have hn := congrFun ((Fintype.expect_eq_zero_iff_of_nonneg hs).mp hzero) w
  exact h.ne ((sub_eq_zero.mp hn).symm)

end Lists

namespace FiniteAlphabet

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [CommRing R]

noncomputable def firstLevel (f : (ι → R) → ℝ) : ℝ := ∑ i, supportMass f {i}

theorem empty_energy (f : (ι → R) → ℝ) : energy ∅ f = (𝔼 x, f x) ^ 2 := by
  unfold energy revealEval
  have hs (x y : ι → R) : splice ∅ x y = y := by funext i; simp [splice]
  simp [posterior_splice, hs]

theorem mass_singleton (i : ι) (f : (ι → R) → ℝ) :
    supportMass f {i} = energy {i} f - (𝔼 x, f x) ^ 2 := by
  have h₀ : Iic (∅ : Finset ι) = {∅} := by ext S; simp
  have h₁ : Iic ({i} : Finset ι) = {∅, {i}} := by
    ext S
    simp only [mem_Iic, mem_insert, mem_singleton]
    exact subset_singleton_iff
  have h₂ := sum_supportMass (∅ : Finset ι) f
  rw [h₀, sum_singleton] at h₂
  have h₃ := sum_supportMass ({i} : Finset ι) f
  rw [h₁, sum_insert (by simp), sum_singleton, h₂, empty_energy] at h₃
  linarith

theorem firstLevel_observed [IsLocalRing R] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord (g ∘ affineMap A b)) :
    firstLevel g ≤ firstLevel (g ∘ affineMap A b) := by
  let e := singletonMatch (localAllMatch A hA) (localAllMatch_card A hA)
  have hm : (𝔼 x, (g ∘ affineMap A b) x) = 𝔼 x, g x :=
    Fintype.expect_equiv (affineBijection A b hA) _ _ (fun _ => rfl)
  unfold firstLevel
  rw [← Equiv.sum_comp e (fun i => supportMass (g ∘ affineMap A b) {i})]
  apply sum_le_sum
  intro i _
  have h := localAllMatch_comparison A b hA ord g hf {i}
  rw [singletonMatch_eq (localAllMatch A hA) (localAllMatch_card A hA)] at h
  change energy {i} g ≤ energy {e i} (g ∘ affineMap A b) at h
  rw [mass_singleton, mass_singleton, hm]
  exact sub_le_sub_right h _

theorem firstLevel_comparison [IsLocalRing R] (L : Matrix ι ι R) (b : ι → R)
    (hL : IsUnit L.det) (ord : ι → LinearOrder R) (f : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord f) :
    firstLevel (f ∘ affineMap L b) ≤ firstLevel f := by
  have he : (f ∘ affineMap L b) ∘ affineMap L⁻¹ (-(L⁻¹ *ᵥ b)) = f := by
    funext x
    simp [affineMap_cancel L b hL]
  have h := firstLevel_observed L⁻¹ (-(L⁻¹ *ᵥ b)) (invertible_inverse_unit L hL)
    ord (f ∘ affineMap L b) (by rwa [he])
  rwa [he] at h

noncomputable def singletonReveal : ι ≃ Reveal ι 1 :=
  Equiv.ofBijective (fun i => ⟨{i}, card_singleton i⟩) ⟨
    fun _ _ h => singleton_inj.mp (congrArg Subtype.val h),
    fun S => by
      obtain ⟨i, hi⟩ := card_eq_one.mp S.prop
      exact ⟨i, Subtype.ext hi.symm⟩⟩

theorem singleton_pivots_saturate [LinearOrder ι] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord (g ∘ affineMap A b))
    (he : firstLevel g = firstLevel (g ∘ affineMap A b))
    (e : Equiv.Perm (Reveal ι 1)) (he' : ∀ S, IsUnit (minor A S (e S)).det)
    (S : Reveal ι 1) :
    energy S.val g = energy (e S).val (g ∘ affineMap A b) := by
  let f := g ∘ affineMap A b
  have hm : (𝔼 x, f x) = 𝔼 x, g x :=
    Fintype.expect_equiv (affineBijection A b hA) _ _ (fun _ => rfl)
  have hsum (h : (ι → R) → ℝ) :
      firstLevel h = ∑ J : Reveal ι 1, (energy J.val h - (𝔼 x, h x) ^ 2) := by
    unfold firstLevel
    refine Eq.trans ?_ (Equiv.sum_comp singletonReveal (fun J : Reveal ι 1 =>
      energy J.val h - (𝔼 x, h x) ^ 2))
    exact sum_congr rfl (fun i _ => mass_singleton i h)
  have hle (T : Reveal ι 1) : 0 ≤ energy (e T).val f - energy T.val g := sub_nonneg.mpr
    (reveal_comparison A b hA T (e T) (he' T) ord g hf _ square_convex)
  have hzero : ∑ T : Reveal ι 1, (energy (e T).val f - energy T.val g) = 0 := by
    change firstLevel g = firstLevel f at he
    rw [hsum, hsum, hm, sum_sub_distrib, sum_sub_distrib] at he
    rw [sum_sub_distrib, Equiv.sum_comp e (fun J => energy J.val f)]
    linarith
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun T _ => hle T)).mp hzero S (mem_univ S))).symm

/-- Equality at a matched singleton compares every exterior fiber in the same posterior order. -/
theorem singleton_pivot_alignment [LinearOrder ι] (A : Matrix ι ι R) (b : ι → R)
    (hA : IsUnit A.det) (ord : ι → LinearOrder R) (g : (ι → R) → ℝ)
    (hf : OrderedCoordinates ord (g ∘ affineMap A b)) (S J : Reveal ι 1)
    (hp : IsUnit (minor A S J).det)
    (he : energy S.val g = energy J.val (g ∘ affineMap A b))
    {u v : Fin 1 → R}
    (huv : profileAt (pivotSplit S) g (affineBijection (minor A S J) 0 hp u) ≤
      profileAt (pivotSplit S) g (affineBijection (minor A S J) 0 hp v))
    (w : Rest R J.val) :
    fibers J (g ∘ affineMap A b) (u + shiftFor A b S J w) w ≤
      fibers J (g ∘ affineMap A b) (v + shiftFor A b S J w) w := by
  letI : LinearOrder R := ord (slot J 0)
  let O : LinearOrder (Fin 1 → R) := LinearOrder.lift' (fun a => a 0) (by
    intro a b h
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using h)
  let F (w : Rest R J.val) (a : Fin 1 → R) := fibers J (g ∘ affineMap A b) a w
  let d (w : Rest R J.val) := shiftFor A b S J w
  let e (w : Rest R J.val) : Equiv.Perm (Fin 1 → R) :=
    { toFun := (· + d w)
      invFun := (· - d w)
      left_inv := fun a => add_sub_cancel_right _ _
      right_inv := fun a => sub_add_cancel _ _ }
  have hF (w : Rest R J.val) : @Monotone (Fin 1 → R) ℝ O.toPreorder _ (F w) := by
    intro a b h
    have hb : a 0 ≤ b 0 := h
    have ha : Function.update a 0 (a 0) = a := by simp
    have hb' : Function.update a 0 (b 0) = b := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    exact ha ▸ hb' ▸ fibers_monotone J _ ord hf w 0 a hb
  have he' : (𝔼 a, (𝔼 w, F w (e w a)) ^ 2) = 𝔼 a, (𝔼 w, F w a) ^ 2 := by
    change (𝔼 a, shiftedProfile (fibers J (g ∘ affineMap A b)) (shiftFor A b S J) a ^ 2) =
      𝔼 a, (𝔼 w, F w a) ^ 2
    have hr (a : Fin 1 → R) : (𝔼 w, F w a) = profileAt (pivotSplit J) (g ∘ affineMap A b) a := rfl
    simp_rw [hr, ← relabel_profile A b hA S J hp]
    rw [Fintype.expect_equiv (affineBijection (minor A S J) 0 hp) _
      (fun a => profileAt (pivotSplit S) g a ^ 2) (fun _ => rfl)]
    simpa only [energy, revealEval_pivot] using he
  apply @rearrange_square_alignment (Fin 1 → R) (Rest R J.val) _ _ O F hF e he' u v _ w
  change shiftedProfile (fibers J (g ∘ affineMap A b)) (shiftFor A b S J) u ≤
    shiftedProfile (fibers J (g ∘ affineMap A b)) (shiftFor A b S J) v
  simpa only [relabel_profile A b hA S J hp] using huv

#print axioms firstLevel_comparison
#print axioms singleton_pivot_alignment
#print axioms Affine.rearrange_square_alignment

end FiniteAlphabet
end Affine



