import Tower.UniformPair

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.LocalGlobal
noncomputable section

variable {ps : List ℕ} {p q : ℕ} {g : Index 1 → O .B} {d : ℤ}
variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ v, AddCommGroup (L v)]
  {loc : ∀ v, G →+ L v} {δ : H →+ G}

/-- The zero cross bit reduces the actual localization kernel of a
same-type two-prime twist to the diagonal test, before diagonal parity. -/
def sameTypeEquiv (D : Data) (hp : D.good p) (hq : D.good q)
    (ne : p ≠ q) (edge : D.edge p q = false)
    (A : UniformDescent (ps := ps) .B d (twoPrimes p q) (fun _ => SplitCoord) loc δ)
    (b : Batch ps (twoPrimes p q)) (s : ∀ i, Split (twoPrimes p q i) (g i))
    (hs : Valid ps) (C : BChart A s)
    (cross : ∀ i j, j ≠ i → (C.coords i).unit false (image (g j)) =
      tok (D.edge (twoPrimes p q j) (twoPrimes p q i)))
    (away : ∀ l, l.Prime → l ∉ ps → (∀ i, l ≠ twoPrimes p q i) → ¬l ∣ 2*3*11*71*d.natAbs)
    (V : (l : ℕ) → Subgroup (Fibre .B l)) (z : Class .B) (normBit mark : Old .B ps → Bool)
    (norm : ∀ i y, readBit ((C.coords i).normUnit y.val) = normBit y)
    (sameMark : ∀ i y, readBit ((C.coords i).unit false y.val) = mark y)
    (same : ∀ l, l = 0 ∨ l ∈ ps → A.oldImage l = V l)
    (rational : ∀ l, l = 0 ∨ l ∈ ps → ∀ i,
      localize .B l (rat .B (twoPrimes p q i)) = localize .B l (rat .B 797))
    (ray : ∀ l, l = 0 ∨ l ∈ ps → ∀ i, localize .B l (image (g i)) = localize .B l z) :
    selmer loc δ ≃ Diagonal.Rows (fun y u => OldLocal V ps (y.val * useBit z u)) mark
      (C.diag A s (0,false)) (C.diag A s (0,true)) := by
  refine (bFlat A b s hs C D cross away V (fun _ => z) normBit (fun y _ => mark y) norm
    sameMark same rational ray).trans ?_
  refine (Equiv.subtypeEquivRight ?_).trans (sameTypeRows V z mark _ _)
  rintro ⟨y,x⟩
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [zero_incoming D hp hq ne edge,read_one,Bool.xor_false]
  obtain ⟨j,c⟩ := i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  cases c <;> rfl

/-- Translation by the checked correction gives the one-dimensional
old fibre in either parity. -/
def correctionFibre (hs : Valid ps) (V : (l : ℕ) → Subgroup (Fibre .B l))
    (z : Class .B) (c : Old .B ps) (hc : OldLocal V ps (c.val*z)) (u : Bool) :
    {y : Old .B ps // OldLocal V ps (y.val * useBit z u)} ≃ {y : Old .B ps // OldLocal V ps y.val} := by
  have closed (y : Old .B ps) : Supported ps (y.val * c.val) := by
    apply (good_tests hs _).mpr
    intro p hp h
    exact unram_mul ((good_tests hs _).mp y.property p hp h) ((good_tests hs _).mp c.property p hp h)
  let e : Old .B ps ≃ Old .B ps :=
    ⟨fun y => if u then ⟨y.val*c.val,closed y⟩ else y,
      fun y => if u then ⟨y.val*c.val,closed y⟩ else y,
      fun y => by cases u <;> simp [mul_assoc,sq_id],fun y => by cases u <;> simp [mul_assoc,sq_id]⟩
  apply e.subtypeEquiv
  intro y
  cases u
  · simp [e]
  · change OldLocal V ps (y.val*z) ↔ OldLocal V ps (y.val*c.val)
    have h1 : (y.val*z)*(c.val*z) = y.val*c.val := by
      rw [mul_mul_mul_comm,sq_id,mul_one]
    have h2 : (y.val*c.val)*(c.val*z) = y.val*z := by
      rw [mul_assoc _ c.val,← mul_assoc c.val c.val z,sq_id,one_mul]
    constructor
    · intro a l hl
      rw [← h1,map_mul]
      exact (V l).mul_mem (a l hl) (hc l hl)
    · intro a l hl
      rw [← h2,map_mul]
      exact (V l).mul_mem (a l hl) (hc l hl)

#print axioms sameTypeEquiv
#print axioms correctionFibre
end
end Seven.Tower.Uniform
