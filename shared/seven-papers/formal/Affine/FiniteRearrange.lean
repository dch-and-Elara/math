import Affine.Rearrange
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Order.Monotone.MonovaryOrder
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous

open scoped BigOperators
open Finset

namespace Affine

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Lists

variable {α ω : Type*} [Fintype α] [Fintype ω]

theorem exists_sorted_perm [O₀ : LinearOrder α] (c : α → ℝ) :
    ∃ e : Equiv.Perm α, Monotone (c ∘ e) := by
  classical
  have h : Monovary c (fun _ => (0 : ℝ)) := by simp [Monovary]
  obtain ⟨O, hc, _⟩ := h.exists_monotone
  let e₀ := @Finset.orderIsoOfFin α O₀ univ (Fintype.card α) Finset.card_univ
  let e₁ := @Finset.orderIsoOfFin α O univ (Fintype.card α) Finset.card_univ
  let E (e : Fin (Fintype.card α) ≃ (Finset.univ : Finset α)) : Fin (Fintype.card α) ≃ α :=
    e.trans (Equiv.subtypeUnivEquiv (fun _ => mem_univ _))
  let p := (E e₀.toEquiv).symm.trans (E e₁.toEquiv)
  refine ⟨p, ?_⟩
  intro a b hab
  have h₀ : e₀.toEquiv.symm ⟨a, mem_univ a⟩ ≤ e₀.toEquiv.symm ⟨b, mem_univ b⟩ := by
    letI : LinearOrder α := O₀
    exact e₀.symm.monotone hab
  have h₁ := hc (e₁.monotone h₀)
  exact h₁

theorem mean_rearrange_mul [LinearOrder α] (c F : α → ℝ)
    (hc : Monotone c) (hF : Monotone F) (e : Equiv.Perm α) :
    (𝔼 a, c a * F (e a)) ≤ 𝔼 a, c a * F a := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right ((hc.monovary hF).sum_mul_comp_perm_le_sum_mul (σ := e)) (by positivity)

theorem finite_convex_rearrange [LinearOrder α] (F : ω → α → ℝ)
    (hF : ∀ w, Monotone (F w)) (e : ω → Equiv.Perm α)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    (𝔼 a, φ (𝔼 w, F w (e w a))) ≤ 𝔼 a, φ (𝔼 w, F w a) := by
  classical
  cases isEmpty_or_nonempty α
  · simp [Finset.expect]
  let u (a : α) := 𝔼 w, F w (e w a)
  let v (a : α) := 𝔼 w, F w a
  change (𝔼 a, φ (u a)) ≤ 𝔼 a, φ (v a)
  have hcont : Continuous φ := by
    rw [← continuousOn_univ]
    simpa using hφ.continuousOn_interior
  by_contra! hn
  let ε := ((𝔼 a, φ (u a)) - 𝔼 a, φ (v a)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hypot (a : α) := hφ.exists_affine_le_of_lt_real (Set.mem_univ (u a))
    (show φ (u a) - ε < φ (u a) by linarith) isClosed_univ hcont.continuousOn.lowerSemicontinuousOn
  choose c b hb he using hypot
  obtain ⟨p, hp⟩ := exists_sorted_perm c
  let C (a : α) := c (p a)
  have hC : Monotone C := hp
  have hs (w : ω) :
      (𝔼 a, C a * F w (e w (p a))) ≤ 𝔼 a, C a * F w a :=
    mean_rearrange_mul C (F w) hC (hF w) (p.trans (e w))
  have hs' : (𝔼 a, C a * u (p a)) ≤ 𝔼 a, C a * v a := by
    simp only [u, v, mul_expect, expect_comm (univ : Finset α) (univ : Finset ω)]
    exact expect_le_expect (fun w _ => hs w)
  have hbound : (𝔼 a, (C a * v a + b (p a))) ≤ 𝔼 a, φ (v a) :=
    expect_le_expect (fun a _ => hb (p a) (v a) (Set.mem_univ _))
  have he' : (𝔼 a, (C a * u (p a) + b (p a))) = (𝔼 a, φ (u a)) - ε := by
    simp only [C, he, expect_sub_distrib]
    rw [Fintype.expect_equiv p _ (fun a => φ (u a)) (fun _ => rfl), Fintype.expect_const]
  rw [expect_add_distrib] at he' hbound
  dsimp [ε] at he'
  linarith

theorem finite_bilinear_rearrange [LinearOrder α] (F H : ω → α → ℝ)
    (hF : ∀ w, Monotone (F w)) (hH : ∀ w, Monotone (H w))
    (e : ω → Equiv.Perm α) :
    (𝔼 a, (𝔼 w, F w (e w a)) * (𝔼 w, H w (e w a))) ≤
      𝔼 a, (𝔼 w, F w a) * (𝔼 w, H w a) := by
  have hc (w w' : ω) :
      (𝔼 a, F w (e w a) * H w' (e w' a)) ≤ 𝔼 a, F w a * H w' a := by
    have he : (𝔼 a, F w (e w a) * H w' (e w' a)) =
        𝔼 a, F w a * H w' (e w' ((e w).symm a)) := by
      apply Fintype.expect_equiv (e w)
      intro a
      simp
    rw [he]
    exact mean_rearrange_mul _ _ (hF w) (hH w') ((e w).symm.trans (e w'))
  simp_rw [expect_mul_expect, expect_comm (univ : Finset α) (univ : Finset ω)]
  exact expect_le_expect (fun w _ => expect_le_expect (fun w' _ => hc w w'))

end Lists

section Product

variable {R ι ω : Type*} [AddGroup R] [Fintype R] [Fintype ι] [DecidableEq ι] [Fintype ω]

def OrderedCoordinates (ord : ι → LinearOrder R) (F : (ι → R) → ℝ) : Prop :=
  ∀ i (x : ι → R), @Monotone R ℝ (ord i).toPreorder _ (fun a => F (Function.update x i a))

noncomputable def shiftedProfile (F : (ι → R) → ω → ℝ) (d : ω → ι → R) (x : ι → R) : ℝ :=
  𝔼 w, F (x + d w) w

def truncateShift (T : Finset ι) (d : ω → ι → R) : ω → ι → R :=
  fun w i => if i ∈ T then d w i else 0

private theorem align_one
    (ord : ι → LinearOrder R) (F : (ι → R) → ω → ℝ)
    (hF : ∀ w, OrderedCoordinates ord (fun x => F x w))
    (d : ω → ι → R) (S : Finset ι) (i : ι) (hi : i ∉ S)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    (𝔼 x, φ (shiftedProfile F (truncateShift (insert i S) d) x)) ≤
      𝔼 x, φ (shiftedProfile F (truncateShift S d) x) := by
  classical
  letI : LinearOrder R := ord i
  let E := Equiv.funSplitAt i R
  let p (w : ω) : Equiv.Perm R :=
    { toFun := (· + d w i)
      invFun := (· - d w i)
      left_inv := fun _ => add_sub_cancel_right _ _
      right_inv := fun _ => sub_add_cancel _ _ }
  let G (z : { j : ι // j ≠ i } → R) (w : ω) (a : R) :=
    F (E.symm (a, z) + truncateShift S d w) w
  have hsplit (a b : R) (z : { j : ι // j ≠ i } → R) (w : ω) :
      E.symm (b, z) + truncateShift S d w =
      Function.update (E.symm (a, z) + truncateShift S d w) i b := by
    funext j
    by_cases h : j = i
    · subst j; simp [E, truncateShift, hi]
    · simp [E, h]
  have hG (z : { j : ι // j ≠ i } → R) (w : ω) : Monotone (G z w) := by
    intro a b hab
    change F (E.symm (a,z) + truncateShift S d w) w ≤
      F (E.symm (b,z) + truncateShift S d w) w
    rw [hsplit a a, hsplit a b]
    exact hF w i _ hab
  have hshift (x : ι → R) (w : ω) :
      x + truncateShift (insert i S) d w = E.symm (p w (E x).1, (E x).2) + truncateShift S d w := by
    funext j
    by_cases h : j = i
    · subst j; simp [E, p, truncateShift, hi]
    · simp [E, truncateShift, h]
  rw [Fintype.expect_equiv E _ (fun az => φ (𝔼 w, G az.2 w (p w az.1))) (fun x => by
    simp only [shiftedProfile, G, hshift])]
  rw [Fintype.expect_equiv E _ (fun az => φ (𝔼 w, G az.2 w az.1)) (fun x => by
    change φ (shiftedProfile F (truncateShift S d) x) =
      φ (𝔼 w, F (E.symm (E x) + truncateShift S d w) w)
    rw [E.symm_apply_apply]
    rfl)]
  rw [← univ_product_univ, expect_product, expect_product,
    expect_comm (univ : Finset R), expect_comm (univ : Finset R)]
  exact expect_le_expect (fun z _ => finite_convex_rearrange (G z) (hG z) p φ hφ)

/-- Convex comparison for arbitrary finite ordered alphabets and coordinate-dependent orders. -/
theorem finite_profile_rearrange (ord : ι → LinearOrder R) (F : (ι → R) → ω → ℝ)
    (hF : ∀ w, OrderedCoordinates ord (fun x => F x w)) (d : ω → ι → R)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    (𝔼 x, φ (shiftedProfile F d x)) ≤ 𝔼 x, φ (shiftedProfile F 0 x) := by
  have hs (S : Finset ι) :
      (𝔼 x, φ (shiftedProfile F (truncateShift S d) x)) ≤
        𝔼 x, φ (shiftedProfile F 0 x) := by
    induction S using Finset.induction_on with
    | empty => have h : truncateShift ∅ d = 0 := by funext w i; simp [truncateShift]
               rw [h]
    | @insert i S hi ih => exact (align_one ord F hF d S i hi φ hφ).trans ih
  have h : truncateShift univ d = d := by funext w i; simp [truncateShift]
  simpa only [h] using hs univ

#print axioms finite_profile_rearrange
#print axioms finite_bilinear_rearrange

end Product
end Affine




