import Characters.Sums
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

namespace Seven.Characters

variable {n : ℕ} {A : Type} [AddCommGroup A]

theorem trace_eigen (act : Cube n → A →+ A)
    (law : ∀ g h t, act g (act h t) = act (g+h) t) (a k : Cube n) (t : A) :
    act k (signedTrace act a t) = entry a k • signedTrace act a t := by
  unfold signedTrace
  rw [map_sum,Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft k)
  intro g
  change act k (entry a g • act g t) = entry a k • entry a (k+g) • act (k+g) t
  rw [map_zsmul,law,← mul_smul]
  have e : entry a k * entry a (k+g) = entry a g := by
    simp only [entry,← sign_add,← dot_add_right,← add_assoc,cube_add_self,zero_add]
  rw [e]

/-- No divisibility by the Galois degree is used. Integral signed traces
are first killed by the orders of their corresponding rational points. -/
theorem rank_zero_of_twists (act : Cube n → A →+ A)
    (id0 : act 0 = AddMonoidHom.id A)
    (law : ∀ g h t, act g (act h t) = act (g+h) t)
    {X : Cube n → Type} [∀ a, AddCommGroup (X a)]
    (inc : ∀ a, X a →+ A)
    (descend : ∀ a t, (∀ g, act g t = entry a g • t) → t ∈ (inc a).range)
    (zero : ∀ a, Module.rank ℤ (X a) = 0) : Module.rank ℤ A = 0 := by
  rw [Module.rank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
  intro t
  have aux (a : Cube n) : ∃ d : ℕ, 0 < d ∧ d • signedTrace act a t = 0 := by
    obtain ⟨x,hx⟩ := descend a _ (fun g => trace_eigen act law a g t)
    have h := (isAddTorsion_iff_isTorsion_int.mpr
      (Module.rank_eq_zero_iff_isTorsion.mp (zero a))) x
    obtain ⟨d,hd,he⟩ := h.exists_nsmul_eq_zero
    exact ⟨d,hd,by rw [← hx,← map_nsmul,he,map_zero]⟩
  choose d hd he using aux
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨(∏ a, d a) * 2^n, Nat.mul_pos (Finset.prod_pos (fun i _ => hd i))
    (by positivity), ?_⟩
  rw [mul_smul, ← signed_trace_total act id0,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem d ha
  rw [hc,mul_comm,mul_smul,he,smul_zero]

#print axioms rank_zero_of_twists
end Seven.Characters
