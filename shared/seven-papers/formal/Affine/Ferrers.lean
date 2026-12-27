import Affine.ObservedAlignment

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Two monotone Boolean lists with the same uniform mean coincide. -/
theorem monotone_boolean_eq_mean (f g : α → ℝ) (hf : Monotone f) (hg : Monotone g)
    (hbf : BoolValued f) (hbg : BoolValued g) (he : (𝔼 x, f x) = 𝔼 x, g x) : f = g := by
  have hle (f g : α → ℝ) (hf : Monotone f) (hg : Monotone g) (hbf : BoolValued f)
      (hbg : BoolValued g) (he : (𝔼 x, f x) = 𝔼 x, g x) (a : α) : f a ≤ g a := by
    by_contra! ha
    have hall (x : α) : g x ≤ f x := by
      rcases le_total x a with hxa|hax
      · have h1 := hg hxa
        rcases hbf a with h|h <;> rcases hbg a with h'|h' <;>
          rcases hbf x with h''|h'' <;> linarith
      · have h1 := hf hax
        rcases hbf a with h|h <;> rcases hbg a with h'|h' <;>
          rcases hbg x with h''|h'' <;> linarith
    have hz : (𝔼 x, (f x - g x)) = 0 := by simp [expect_sub_distrib, he]
    have hzero := (Fintype.expect_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hall x))).mp hz
    exact ha.ne' (sub_eq_zero.mp (congrFun hzero a))
  exact funext fun a => le_antisymm (hle f g hf hg hbf hbg he a)
    (hle g f hg hf hbg hbf he.symm a)

/-- Aligning both native pivots to the same observed rank yields symmetric rank slices. -/
theorem two_pivot_ferrers_symmetry (F : α → α → ℝ)
    (hbool : ∀ a b, F a b = 0 ∨ F a b = 1)
    (hrow : ∀ b, Monotone fun a => F a b) (hcol : ∀ a, Monotone (F a))
    (r c : α → Equiv.Perm α)
    (hobs : ∀ a b, r b a = c a b)
    (hra : ∀ b, Monotone fun z => F ((r b).symm z) b)
    (hca : ∀ a, Monotone fun z => F a ((c a).symm z)) :
    ∀ a b, F a b = F b a := by
  have heqR (b : α) : (fun z => F ((r b).symm z) b) = fun z => F z b :=
    monotone_boolean_eq_mean _ _ (hra b) (hrow b) (fun z => hbool _ _) (fun z => hbool z b)
      (Fintype.expect_equiv (r b).symm _ _ (fun _ => rfl))
  have heqC (a : α) : (fun z => F a ((c a).symm z)) = F a :=
    monotone_boolean_eq_mean _ _ (hca a) (hcol a) (fun z => hbool _ _) (hbool a)
      (Fintype.expect_equiv (c a).symm _ _ (fun _ => rfl))
  have hmean (z : α) : (𝔼 b, F z b) = 𝔼 a, F a z := by
    let e : Equiv.Perm α :=
      { toFun := fun b => (r b).symm z
        invFun := fun a => (c a).symm z
        left_inv := fun b => by
          apply (c ((r b).symm z)).injective
          rw [Equiv.apply_symm_apply, ← hobs, Equiv.apply_symm_apply]
        right_inv := fun a => by
          apply (r ((c a).symm z)).injective
          rw [Equiv.apply_symm_apply, hobs, Equiv.apply_symm_apply] }
    apply Fintype.expect_equiv e
    intro b
    have h : (c (e b)).symm z = b := e.symm_apply_apply b
    have hR : F (e b) b = F z b := congrFun (heqR b) z
    exact hR.symm.trans (by simpa only [h] using congrFun (heqC (e b)) z)
  intro a b
  exact congrFun (monotone_boolean_eq_mean _ _ (hcol a) (hrow a) (hbool a)
    (fun z => hbool z a) (hmean a)) b

variable {K : Type*} [Fintype K] [Field K]

/-- Two identical native Boolean fibers cannot be aligned after distinct translations
    if their nontrivial upper set is aperiodic. -/
theorem aligned_fiber_shift_eq (O P : LinearOrder K) (hap : TranslationAperiodic K O)
    (F : K → ℝ) (hF : @Monotone K ℝ O.toPreorder _ F) (hb : BoolValued F)
    (hn : ∃ a, F a = 1) (hm : ∃ b, F b = 0) (u c d : K) (hu : u ≠ 0)
    (hc : @Monotone K ℝ P.toPreorder _ (fun z => F (u⁻¹ * (z - c))))
    (hd : @Monotone K ℝ P.toPreorder _ (fun z => F (u⁻¹ * (z - d)))) : c = d := by
  let _ := P
  let e (a : K) : Equiv.Perm K :=
    { toFun := fun z => u⁻¹ * (z - a)
      invFun := fun z => u * z + a
      left_inv := fun z => by simp [mul_inv_cancel_left₀ hu]
      right_inv := fun z => by simp [inv_mul_cancel_left₀ hu] }
  have hmean (a : K) : (𝔼 z, F (u⁻¹ * (z - a))) = 𝔼 z, F z :=
    Fintype.expect_equiv (e a) _ _ (fun _ => rfl)
  have he := monotone_boolean_eq_mean _ _ hc hd (fun z => hb _) (fun z => hb _)
    ((hmean c).trans (hmean d).symm)
  let U : Set K := {a | F a = 1}
  have hproper : U ≠ Set.univ := by
    obtain ⟨b,hb⟩ := hm
    intro h
    have hm : b ∈ U := h.symm ▸ Set.mem_univ b
    change F b = 1 at hm
    rw [hb] at hm
    norm_num at hm
  have hupp (a b : K) (ha : a ∈ U) (h : @LE.le K O.toLE a b) : b ∈ U := by
    have hle := hF h
    change F a = 1 at ha
    change F b = 1
    rcases hb b with he|he <;> linarith
  have htr (a : K) (ha : a ∈ U) : a + u⁻¹ * (c-d) ∈ U := by
    have h := congrFun he (u*a+c)
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ hu] at h
    have halg : u⁻¹ * (u*a+c-d) = a + u⁻¹ * (c-d) := by
      rw [add_sub_assoc, mul_add, inv_mul_cancel_left₀ hu]
    rw [halg] at h
    exact h.symm.trans ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hap U hn hproper hupp _ htr)).resolve_left (inv_ne_zero hu))

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.two_pivot_ferrers_symmetry
#print axioms Affine.FiniteAlphabet.aligned_fiber_shift_eq
