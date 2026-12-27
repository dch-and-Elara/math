import Tower.ReducedParity
namespace Seven.Tower.Diagonal
noncomputable section

/-- The full divisible summand need not be finite. Only its 2-kernel
enters the counting argument. -/
structure Reduced (A : Type) [AddCommGroup A] where
  B : Type
  [groupB : AddCommGroup B]
  [finiteB : Fintype B]
  π : A →+ B
  onto : Function.Surjective π
  divisible : ∀ x, π x = 0 → ∃ y, π y = 0 ∧ (2:ℕ) • y = x
  primary : ∀ x : B, ∃ k : ℕ, (2^k:ℕ) • x = 0
  P : Type
  [groupP : AddCommGroup P]
  pair : B →+ B →+ P
  alt : ∀ x, pair x x = 0
  perfect : ∀ x, x ≠ 0 → ∃ y, pair x y ≠ 0

attribute [instance] Reduced.groupB Reduced.finiteB Reduced.groupP
namespace Reduced
variable {A : Type} [AddCommGroup A] (D : Reduced A)

abbrev kerTwo := {x : Two A // D.π x.val = 0}

theorem lift (b : Two D.B) : ∃ x : Two A, D.π x.val = b.val := by
  obtain ⟨a,ha⟩ := D.onto b.val
  obtain ⟨u,h0,hu⟩ := D.divisible ((2:ℕ) • a) (by rw [map_nsmul,ha,b.property])
  exact ⟨⟨a-u,by rw [smul_sub,hu,sub_self]⟩,by change D.π (a-u) = _; rw [map_sub,h0,sub_zero,ha]⟩

def splitting : Two A ≃ D.kerTwo × Two D.B := by
  choose f hf using D.lift
  let h (x : Two A) : Two D.B := ⟨D.π x.val,by rw [← map_nsmul,x.property,map_zero]⟩
  refine ⟨fun x => (⟨⟨x.val-(f (h x)).val,?_⟩,?_⟩,h x),
    fun p => ⟨p.1.val.val+(f p.2).val,?_⟩,?_,?_⟩
  · rw [smul_sub,x.property,(f _).property,sub_zero]
  · change D.π (x.val - (f (h x)).val) = _
    rw [map_sub,hf]; exact sub_self _
  · rw [smul_add,p.1.val.property,(f _).property,add_zero]
  · intro x
    exact Subtype.ext (sub_add_cancel _ _)
  · rintro ⟨x,y⟩
    have back : h ⟨x.val.val+(f y).val,by rw [smul_add,x.val.property,(f _).property,add_zero]⟩ = y := by
      apply Subtype.ext
      change D.π (x.val.val+(f y).val) = _
      rw [map_add,x.property,hf,zero_add]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) back
    change x.val.val+(f y).val-(f (h _)).val = _
    rw [back,add_sub_cancel_right]

theorem count : Nat.card (Two A) = Nat.card D.kerTwo * Nat.card (Two D.B) :=
  (Nat.card_congr D.splitting).trans (Nat.card_prod _ _)

theorem exclude : Nat.card (Two D.B) ≠ 2 := not_two D.primary D.pair D.alt D.perfect

end Reduced

/-- A common two-kernel size for the divisible parts and a common
rank rule out Selmer orders 8 and 4 across an isogeny. -/
theorem obstruction {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (D : Reduced A) (E : Reduced B) (r : ℕ)
    (common : Nat.card D.kerTwo = Nat.card E.kerTwo)
    (left : 8 = 2^(r+1)*Nat.card (Two A))
    (right : 4 = 2^(r+1)*Nat.card (Two B)) : False := by
  rw [D.count,common,← mul_assoc,pow_succ',mul_assoc 2 (2^r)] at left
  rw [E.count,← mul_assoc,pow_succ',mul_assoc 2 (2^r)] at right
  let k := 2^r * Nat.card E.kerTwo
  have l : 8 = 2*k*Nat.card (Two D.B) := left
  have u : 4 = 2*k*Nat.card (Two E.B) := right
  have hn : 0 < Nat.card (Two E.B) := by
    have : Nonempty (Two E.B) := ⟨⟨0,by simp⟩⟩
    exact Nat.card_pos
  have hk : k ≠ 0 := by intro h;rw [h] at u; norm_num at u
  have small : k ≤ 2 := by nlinarith
  rcases show k = 1 ∨ k = 2 by omega with h|h
  · apply E.exclude;rw [h] at u;omega
  · apply D.exclude;rw [h] at l;omega

#print axioms obstruction
end
end Seven.Tower.Diagonal
