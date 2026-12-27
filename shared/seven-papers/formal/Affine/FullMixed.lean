import Affine.FullMove

namespace Affine.FiniteAlphabet.Full

variable {B K : Type*} [DecidableEq B] [Fintype K] [Field K]

theorem swap_label_iff (O : B → LinearOrder K) (π : B → Rk K ≃ K)
    (D : B → B → K) (T : (B → Rk K) → B → Rk K)
    (hstep : ∀ i j x a, π i (T (Function.update x j a) i) =
      π i (T x i) + D i j * (rankList (O j) a - rankList (O j) (x j)))
    (x : B → Rk K) (i l m : B) (hlm : l ≠ m) :
    T x i = T (x ∘ Equiv.swap l m) i ↔
      D i l * (rankList (O l) (x l) - rankList (O l) (x m)) =
        D i m * (rankList (O m) (x l) - rankList (O m) (x m)) := by
  have he : x ∘ Equiv.swap l m = Function.update (Function.update x l (x m)) m (x l) := by
    funext k
    by_cases h : k = l
    · subst k; simp [hlm]
    by_cases h' : k = m
    · subst k; simp
    simp [h,h',Equiv.swap_apply_of_ne_of_ne]
  rw [← (π i).injective.eq_iff,he,hstep,hstep,Function.update_of_ne hlm.symm]
  constructor <;> intro h <;> linear_combination h

/-- With three or more slots an active mixed exterior would force the
    entire observation map to identify two different rank vectors. -/
theorem mixed_inactive (O : B → LinearOrder K) (hap : ∀ i, TranslationAperiodic K (O i))
    (π : B → Rk K ≃ K) (D : B → B → K)
    (T : (B → Rk K) → B → Rk K) (F : (B → Rk K) → ℝ)
    (hb : BoolValued F) (hm : Monotone F) (hs : ∀ i j, RankInvariant F i j)
    (ht : Function.Injective T) (hd : ∀ i, D i i ≠ 0)
    (hn : ∀ i, ∃ j, j ≠ i ∧ D i j ≠ 0)
    (hstep : ∀ i j x a, π i (T (Function.update x j a) i) =
      π i (T x i) + D i j * (rankList (O j) a - rankList (O j) (x j)))
    (hal : ∀ i j, D i j ≠ 0 → ∀ x, F (Function.update x j (T x i)) = F x)
    (h3 : ∀ i j : B, ∃ k, k ≠ i ∧ k ≠ j) : ConstantOnMixedExterior F := by
  rintro x k ⟨p,q,hp,hq,hneq⟩ a b
  by_contra h
  have hx : Active F x k := ⟨a,b,h⟩
  have hpq : p ≠ q := fun e => hneq (congrArg x e)
  let w (i l : B) := D i l * (rankList (O l) (x p) - rankList (O l) (x q))
  have he (i j : B) (hij : D i j ≠ 0) (l m : B) (hl : l ≠ j) (hm' : m ≠ j) :
      w i l = w i m := by
    by_cases hlm : l = m
    · rw [hlm]
    obtain ⟨y,hy,hyl,hym⟩ := move_active F hs x hx hp hq hpq j l m hl hm' hlm
    have hj : Equiv.swap l m j = j := Equiv.swap_apply_of_ne_of_ne hl.symm hm'.symm
    have ha (t) : F (Function.update y j t) =
        F (Function.update (y ∘ Equiv.swap l m) j t) := by
      have h' := update_swap y j l m t
      rw [hj] at h'
      rw [h',hs]
    have heq := active_equal_labels O hap π D T F hb hm hstep hal hij y
      (y ∘ Equiv.swap l m) (by simp [hj]) hy ha
    have hr := (swap_label_iff O π D T hstep y i l m hlm).mp heq
    rw [hyl,hym] at hr
    exact hr
  have heq : T x = T (x ∘ Equiv.swap p q) := by
    funext i
    obtain ⟨j,hji,hij⟩ := hn i
    obtain ⟨t,hti,htj⟩ := h3 i j
    have hh (l : B) : w i l = w i t := by
      by_cases hli : l = i
      · subst l; exact he i j hij i t hji.symm htj
      · exact he i i (hd i) l t hli hti
    exact (swap_label_iff O π D T hstep x i p q hpq).mpr ((hh p).trans (hh q).symm)
  exact hneq (by simpa using congrFun (ht heq) p)

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.mixed_inactive
