import Affine.Ferrers

open Finset

namespace Affine.FiniteAlphabet

variable {I α : Type*} [Fintype I] [DecidableEq I]
variable [LinearOrder α] [OrderBot α] [OrderTop α]
set_option linter.unusedSectionVars false

def MixedExterior (x : I → α) (i : I) : Prop :=
  ∃ j k, j ≠ i ∧ k ≠ i ∧ x j ≠ x k

def ConstantOnMixedExterior (F : (I → α) → ℝ) : Prop :=
  ∀ x i, MixedExterior x i → ∀ a b, F (Function.update x i a) = F (Function.update x i b)

private theorem update_mono {x y : I → α} (h : x ≤ y) (i : I) {a b : α} (hab : a ≤ b) :
    Function.update x i a ≤ Function.update y i b := by
  intro j
  by_cases hj : j = i
  · subst j; simpa using hab
  · simpa [Function.update_of_ne hj] using h j

private theorem update_lower (x : I → α) (i : I) : Function.update x i ⊥ ≤ x := by
  intro j
  by_cases hj : j = i <;> simp [hj]

private theorem update_upper (x : I → α) (i : I) : x ≤ Function.update x i ⊤ := by
  intro j
  by_cases hj : j = i <;> simp [hj]

private theorem update_restore (x : I → α) (i : I) : Function.update x i (x i) = x := by simp

private theorem no_active_constant (F : (I → α) → ℝ) (hF : Monotone F)
    (hn : ∀ x i, F (Function.update x i ⊥) = F (Function.update x i ⊤)) :
    ∀ x y, F x = F y := by
  have hu (x : I → α) (i : I) (a : α) : F (Function.update x i a) = F x := by
    have h1 := hF (update_mono (le_refl x) i (bot_le : (⊥ : α) ≤ a))
    have h2 := hF (update_mono (le_refl x) i (le_top : a ≤ ⊤))
    have h3 := hF (update_lower x i)
    have h4 := hF (update_upper x i)
    linarith only [h1,h2,h3,h4,hn x i]
  intro x y
  let z (s : Finset I) (j : I) := if j ∈ s then y j else x j
  have he (s : Finset I) : F (z s) = F x := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | insert a s ha ih =>
      have h : z (insert a s) = Function.update (z s) a (y a) := by
        funext j
        by_cases h : j = a <;> simp [z,h]
      rw [h, hu, ih]
  simpa [z] using (he univ).symm

/-- Interior homogeneous contexts are inactive in blocks of size at least three. -/
theorem homogeneous_interior_inactive (F : (I → α) → ℝ) (hF : Monotone F)
    (hB : BoolValued F) (hm : ConstantOnMixedExterior F)
    {i j k : I} (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (a : α) (ha : ⊥ < a) (ha' : a < ⊤) :
    F (Function.update (fun _ => a) i ⊥) = F (Function.update (fun _ => a) i ⊤) := by
  let x : I → α := fun _ => a
  let r := Function.update x j ⊤
  let l := Function.update x k ⊥
  by_contra hn
  change F (Function.update x i ⊥) ≠ F (Function.update x i ⊤) at hn
  have hlh := hF (update_mono (le_refl x) i (bot_le : (⊥ : α) ≤ ⊤))
  have hB0 : F (Function.update x i ⊥) = 0 := by
    rcases hB (Function.update x i ⊥) with h|h
    · exact h
    · rcases hB (Function.update x i ⊤) with ht|ht
      · linarith
      · exact (hn (h.trans ht.symm)).elim
  have hB1 : F (Function.update x i ⊤) = 1 := by
    rcases hB (Function.update x i ⊤) with h|h
    · exact (hn (hB0.trans h.symm)).elim
    · exact h
  have mr : MixedExterior r i :=
    ⟨j,k,hji,hki,by simpa [r,x,hkj] using ha'.ne'⟩
  have ml : MixedExterior l i :=
    ⟨j,k,hji,hki,by simpa [l,x,Ne.symm hkj] using ha.ne'⟩
  have xr : x ≤ r := update_upper x j
  have lx : l ≤ x := update_lower x k
  have hr : F r = 1 := by
    have hle := hF (update_mono xr i (le_refl (⊤ : α)))
    rw [hB1] at hle
    have hconst := hm r i mr (r i) ⊤
    rw [update_restore] at hconst
    rcases hB r with h|h <;> linarith
  have hl : F l = 0 := by
    have hle := hF (update_mono lx i (le_refl (⊥ : α)))
    rw [hB0] at hle
    have hconst := hm l i ml (l i) ⊥
    rw [update_restore] at hconst
    rcases hB l with h|h <;> linarith
  have mr' : MixedExterior r k :=
    ⟨i,j,Ne.symm hki,Ne.symm hkj,by simpa [r,x,Ne.symm hji] using ha'.ne⟩
  have ml' : MixedExterior l j :=
    ⟨i,k,Ne.symm hji,hkj,by simpa [l,x,Ne.symm hki] using ha.ne'⟩
  have hkr := hm r k mr' (r k) ⊥
  have hjl := hm l j ml' (l j) ⊤
  rw [update_restore,hr] at hkr
  rw [update_restore,hl] at hjl
  have he : Function.update r k ⊥ = Function.update l j ⊤ := (Function.update_comm hkj _ _ _).symm
  rw [he,← hjl] at hkr
  norm_num at hkr

private def spike (i : I) (a : α) : I → α := Function.update (fun _ => ⊥) i a

private theorem or_from_min_fiber (F : (I → α) → ℝ) (hF : Monotone F)
    (hB : BoolValued F) (hm : ConstantOnMixedExterior F)
    (h3 : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    (i : I) (hbot : F (fun _ => ⊥) = 0) (hi : F (spike i ⊤) = 1) :
    F = fun x => if x = (fun _ => ⊥) then 0 else 1 := by
  classical
  have hstep (i j : I) (hij : i ≠ j) (hi : F (spike i ⊤) = 1) (a : α) (ha : a ≠ ⊥) :
      F (spike j a) = 1 := by
    obtain ⟨k,hki,hkj⟩ := h3 i j
    let z := spike j a
    have hm' : MixedExterior z i := ⟨j,k,Ne.symm hij,hki,by simpa [z,spike,hkj] using ha⟩
    have h := hm z i hm' (z i) ⊤
    rw [update_restore] at h
    have hle : spike i (⊤ : α) ≤ Function.update z i ⊤ :=
      update_mono (fun _ => bot_le) _ le_rfl
    have h1 := hF hle
    rw [hi,←h] at h1
    rcases hB z with h0|h1' <;> linarith
  have hAll (j : I) (a : α) (ha : a ≠ ⊥) : F (spike j a) = 1 := by
    by_cases h : j = i
    · subst j
      obtain ⟨k,hk,_⟩ := h3 i i
      have htb : (⊤ : α) ≠ ⊥ := by intro he; exact ha (le_antisymm (he ▸ le_top) bot_le)
      exact hstep k i hk (hstep i k hk.symm hi ⊤ htb) a ha
    · exact hstep i j (Ne.symm h) hi a ha
  funext x
  by_cases h : x = fun _ => (⊥ : α)
  · simpa [h] using hbot
  · obtain ⟨j,hj⟩ : ∃ j, x j ≠ ⊥ := by
      by_contra! hn
      exact h (funext hn)
    have hle : spike j (x j) ≤ x := by
      intro l
      by_cases hl : l = j <;> simp [spike,hl]
    have H := hF hle
    rw [hAll j _ hj] at H
    rcases hB x with hx|hx
    · linarith
    · simp [h,hx]

theorem block_boolean_shapes (F : (I → α) → ℝ) (hF : Monotone F) (hB : BoolValued F)
    (hm : ConstantOnMixedExterior F) (h3 : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j) :
    (∀ x y, F x = F y) ∨
      (∀ x, F x = if x = fun _ => (⊥ : α) then 0 else 1) ∨
      (∀ x, F x = if x = fun _ => (⊤ : α) then 1 else 0) := by
  classical
  by_cases hn : ∀ x i, F (Function.update x i ⊥) = F (Function.update x i ⊤)
  · exact Or.inl (no_active_constant F hF hn)
  push Not at hn
  obtain ⟨x,i,hi⟩ := hn
  obtain ⟨j,hji,_⟩ := h3 i i
  obtain ⟨k,hki,hkj⟩ := h3 i j
  have hnm : ¬ MixedExterior x i := fun h => hi (hm x i h ⊥ ⊤)
  let a := x j
  have ho (b : α) : Function.update x i b = Function.update (fun _ => a) i b := by
    funext l
    by_cases hl : l = i
    · simp [hl]
    · have he : x l = a := by
        by_contra hh
        exact hnm ⟨l,j,hl,hji,hh⟩
      simp [Function.update_of_ne hl,he]
  rw [ho,ho] at hi
  have hl := hF (update_mono (x := fun _ => a) (y := fun _ => a)
    le_rfl i (bot_le : (⊥ : α) ≤ ⊤))
  have hb : F (Function.update (fun _ => a) i ⊥) = 0 :=
    (hB _).elim id (fun h => (hB _).elim (fun h' => by linarith) (fun h' => (hi (h.trans h'.symm)).elim))
  have ht : F (Function.update (fun _ => a) i ⊤) = 1 :=
    (hB _).elim (fun h => (hi (hb.trans h.symm)).elim) id
  by_cases hbot : a = ⊥
  · apply Or.inr ∘ Or.inl
    rw [hbot] at hb ht
    have hbot' : F (fun _ => ⊥) = 0 := by simpa using hb
    exact congrFun (or_from_min_fiber F hF hB hm h3 i hbot' ht)
  · have htop : a = ⊤ := by
      by_contra hne
      exact hi (homogeneous_interior_inactive F hF hB hm hji hki hkj a
        (lt_of_le_of_ne bot_le (Ne.symm hbot)) (lt_of_le_of_ne le_top hne))
    rw [htop] at hb ht
    right; right
    let D : (I → αᵒᵈ) → ℝ := fun w => 1 - F w
    have hD : Monotone D := fun a b h => sub_le_sub_left (hF (fun i => h i)) _
    have hBD : BoolValued D := by intro x; rcases hB x with h|h <;> simp [D,h]
    have hmD : ConstantOnMixedExterior D := fun x i h a b => congrArg (1 - ·) (hm x i h a b)
    have h0 : D (fun _ => ⊥) = 0 := by
      have he : F (fun _ => ⊤) = 1 := by simpa using ht
      change 1 - F (fun _ => (⊤ : α)) = 0
      rw [he,sub_self]
    have h1 : D (spike i ⊤) = 1 := by
      change 1 - F (Function.update (fun _ => ⊤) i ⊥) = 1
      rw [hb,sub_zero]
    intro x
    have he := congrFun (or_from_min_fiber D hD hBD hmD h3 i h0 h1) x
    change 1 - F x = (if x = fun _ => (⊤ : α) then 0 else 1) at he
    split_ifs at * <;> linarith

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.block_boolean_shapes
