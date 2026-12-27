import Tower.ReducedOrder

namespace Seven.Tower.Diagonal
noncomputable section

/-- Two primes of the same type and zero cross symbol. The old rows
see only the product of the two marked generators' squareclasses. -/
abbrev Rows {Y : Type} (old : Y → Bool → Prop) (b : Y → Bool) (v w : Bool) :=
  {a : Y × Column // old a.1 (a.2.1 ^^ a.2.2) ∧
    (b a.1 ^^ (a.2.1 && v)) = false ∧ (b a.1 ^^ (a.2.2 && w)) = false}

abbrev Kernel (v w : Bool) := {a : Column // (a.1 && v) = false ∧ (a.2 && w) = false}

variable {Y : Type} (old : Y → Bool → Prop) (b : Y → Bool)
  (f : ∀ e, {y : Y // old y e} ≃ Bool)
  (zero : ∀ y e, old y e → b y = false)

def rowEquiv (v w : Bool) (f : ∀ e, {y : Y // old y e} ≃ Bool)
    (zero : ∀ y e, old y e → b y = false) :
    Rows old b v w ≃ Bool × Kernel v w where
  toFun a := (f _ ⟨a.val.1,a.property.1⟩,⟨a.val.2,by
    have e := a.property.2
    rw [zero _ _ a.property.1] at e
    simpa using e⟩)
  invFun a := by
    let y := (f (a.2.val.1 ^^ a.2.val.2)).symm a.1
    exact ⟨(y.val,a.2.val),y.property,by
      simp [zero _ _ y.property,a.2.property.1,a.2.property.2]⟩
  left_inv := by
    rintro ⟨⟨y,u⟩,h⟩
    apply Subtype.ext
    simp
  right_inv := by
    rintro ⟨e,⟨u,h⟩⟩
    simp

include f zero in
theorem mixed (v w : Bool) (ne : v ≠ w) : Nat.card (Rows old b v w) = 4 := by
  rw [Nat.card_congr (rowEquiv old b v w f zero),Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  cases v <;> cases w <;> first | contradiction | decide

/-- Inputs concern two single descents and the reduced pairings,
without a parity hypothesis. -/
structure Pair (v w : Bool) where
  A : Type
  B : Type
  [groupA : AddCommGroup A]
  [groupB : AddCommGroup B]
  J : Reduced A
  H : Reduced B
  r : ℕ
  corank : Nat.card J.kerTwo = Nat.card H.kerTwo
  Y : Type
  old : Y → Bool → Prop
  b : Y → Bool
  fiber : ∀ e, {y : Y // old y e} ≃ Bool
  vanish : ∀ y e, old y e → b y = false
  jCount : 8 = 2^(r+1)*Nat.card (Two A)
  bCount : Nat.card (Rows old b v w) = 2^(r+1)*Nat.card (Two B)

attribute [instance] Pair.groupA Pair.groupB

theorem Pair.equal {v w : Bool} (d : Pair v w) : v = w := by
  by_contra h
  exact obstruction d.J d.H d.r d.corank d.jCount
    ((mixed d.old d.b d.fiber d.vanish v w h).symm.trans d.bCount)

open Seven.Tower.Primes

theorem all (D : Data) (diag : ℕ → Bool) (p : diag 797 = false) (q : diag 1181 = false)
    (two : ∀ i j, D.good i → D.good j → D.side i = D.side j → i ≠ j →
      D.edge i j = false → Nonempty (Pair (diag i) (diag j))) :
    ∀ i, D.good i → diag i = false := by
  intro i hi
  let v := if D.side i then 1181 else 797
  have seed : D.good v ∧ D.side v = D.side i ∧ diag v = false := by
    unfold v
    cases D.side i
    · exact ⟨D.p0.1,D.p0.2,p⟩
    · exact ⟨D.q0.1,D.q0.2,q⟩
  obtain ⟨j,hj,hc,h⟩ := D.choose {i,v} (D.side i) (fun _ => false)
  obtain ⟨ij,e⟩ := h i (by simp) hi
  obtain ⟨vj,e'⟩ := h v (by simp) seed.1
  obtain ⟨s⟩ := two i j hi hj hc.symm ij.ne e
  obtain ⟨t⟩ := two v j seed.1 hj (seed.2.1.trans hc.symm) vj.ne e'
  exact s.equal.trans (t.equal.symm.trans seed.2.2)

#print axioms all
end
end Seven.Tower.Diagonal
