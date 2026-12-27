import Tower.NormMaps
import Tower.NormRoots

namespace Seven.Tower.Norm
open Primes Polynomial
noncomputable section
variable {A B U : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]

theorem two_card {X : Type} [AddCommGroup X] (t : X) (ht : t ≠ 0)
    (hx : ∀ x : X, x + x = 0 ↔ x = 0 ∨ x = t) :
    Nat.card (twice X).ker = 2 := by
  let f : Bool → (twice X).ker := fun b => ⟨if b then t else 0,by
    rw [AddMonoidHom.mem_ker]
    simp only [twice,nsmulAddMonoidHom_apply,two_smul,hx]
    cases b <;> simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e := congrArg Subtype.val h
      cases x <;> cases y <;> simp_all [f]
    · rintro ⟨x,hx'⟩
      rcases (hx x).mp (by simpa [twice,two_smul] using AddMonoidHom.mem_ker.mp hx') with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

/-- The branch class is represented by (0,0) minus infinity. Only
the squareclass of its norm and the Kummer test on doubles are needed. -/
structure Branch (D : Data) (l : ℕ) (Q : Points A B U) where
  a : A
  b : B
  same : Q.i a = Q.j b
  order_two : Q.i a + Q.i a = 0
  divisor : U → (D.K l)[X]
  div_monic : ∀ u, u + u = 0 → (divisor u).Monic
  div_dvd : ∀ u, u + u = 0 → divisor u ∣ D.branchPoly l
  div_inj : ∀ u v, u+u = 0 → v+v = 0 → divisor u = divisor v → u = v
  empty : divisor 0 = 1
  full : divisor (Q.i a) = D.branchPoly l
  norm : U → D.K l
  scale : D.K l
  unit : scale ≠ 0
  at_branch : norm (Q.i a) = -71 * scale^2
  doubles : ∀ u, IsSquare (norm (u+u))

namespace Branch
variable {D : Data} {l : ℕ} {Q : Points A B U} (H : Branch D l Q)
include H

theorem two (avoid : ¬ D.good 85121) (u : U) : u + u = 0 ↔ u = 0 ∨ u = Q.i H.a := by
  constructor
  · intro hu
    rcases D.divisor_cases avoid l _ (H.div_monic u hu) (H.div_dvd u hu) with e|e
    · exact Or.inl (H.div_inj _ _ hu (zero_add 0) (e.trans H.empty.symm))
    · exact Or.inr (H.div_inj _ _ hu H.order_two (e.trans H.full.symm))
  · rintro (rfl|rfl)
    · exact zero_add _
    · exact H.order_two

theorem nondivisible (avoid : ¬ D.good 85121) : Q.i H.a ∉ (twice U).range := by
  rintro ⟨u,hu⟩
  have h : u+u = Q.i H.a := by simpa [twice,two_smul] using hu
  have hm := H.doubles u
  rw [h,H.at_branch] at hm
  obtain ⟨z,hz⟩ := hm
  apply D.branch_norm avoid l
  refine ⟨z/H.scale,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ H.unit),sq z]
  exact hz

theorem global_indices [Finite A] [Finite B] [Finite U] (avoid : ¬ D.good 85121) :
    Nat.card Q.N.ker = 2 ∧ Nat.card Q.R.ker = 2 ∧
    Q.N.range.index = 4 ∧ Q.R.range.index = 1 := by
  have hd := H.nondivisible avoid
  have hn : Q.i H.a ≠ 0 := fun h => hd (h.symm ▸ (twice U).range.zero_mem)
  have hu := two_card _ hn (H.two avoid)
  have hb : Nat.card (twice B).ker = 2 := by
    apply two_card H.b
    · intro h; exact hn (H.same.trans (by rw [h,map_zero]))
    intro b
    rw [← Q.inj'.eq_iff,map_add,map_zero,H.two avoid,H.same,← Q.j.map_zero,
      Q.inj'.eq_iff,Q.inj'.eq_iff]
  have kn := Q.norm_kernel.trans hb
  have kr := Q.res_kernel.trans hb
  have ht : (twice U).range.index = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (twice U).range from Nat.card_pos)
    rw [AddSubgroup.card_mul_index,mul_comm,← hu,AddSubgroup.card_ker_mul_card_range]
  have le : (twice U).range ≤ Q.R.range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨Q.N u,by simpa [twice,two_smul] using Q.rn u⟩
  have ne : Q.R.range ≠ (twice U).range := by
    intro h
    apply hd
    rw [← h]
    exact ⟨(H.a,0),by change Q.i H.a + Q.j 0 = _; simp⟩
  have hr : Q.R.range.index = 1 := by
    have eq := AddSubgroup.relIndex_mul_index le
    rw [ht] at eq
    have he : (twice U).range.relIndex Q.R.range ≠ 1 := by
      intro hh
      exact ne (le.antisymm (AddSubgroup.relIndex_eq_one.mp hh)).symm
    rcases (Nat.dvd_prime Nat.prime_two).mp (dvd_of_mul_left_eq _ eq) with h|h
    · exact h
    · rw [h] at eq; omega
  refine ⟨kn,kr,?_,hr⟩
  have e1 := AddSubgroup.card_ker_mul_card_range Q.N
  have e2 := AddSubgroup.card_ker_mul_card_range Q.R
  have e3 := Q.R.range.index_mul_card
  rw [kn] at e1
  rw [kr] at e2
  rw [hr,one_mul] at e3
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card Q.N.range from Nat.card_pos)
  rw [AddSubgroup.index_mul_card,← e2,e3,← e1,← mul_assoc]
  rfl

end Branch
end
#print axioms Branch.two
#print axioms Branch.global_indices
end Seven.Tower.Norm
