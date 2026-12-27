import Tower.UniformStandardCompletions

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Ambient
noncomputable section

private abbrev PrimesOver (a : Side) (p : ℕ) :=
  {I : Ideal (O a) // I.IsPrime ∧ (p : O a) ∈ I}

private def FreshFactor.primeOver {a : Side} {p : ℕ} (Q : FreshFactor a p) : PrimesOver a p :=
  ⟨ideal Q.place.g,(maximal Q.place.prime).isPrime,Ideal.mem_span_singleton.mpr Q.divides⟩

variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p)

include F hp in
theorem inert_localDim : localDim .J p = 1 := by
  let Q := inertFactor F hp
  let _ : Unique (PrimesOver .J p) :=
    ⟨⟨Q.primeOver⟩,fun I => Subtype.ext (inert_primes_above F hp I.val I.property.1 I.property.2)⟩
  rw [localDim,ite_eq_right (F.family.D.prime p hp).ne_zero,ite_eq_right (good_odd F hp),add_zero,Nat.card_unique]

include F hp in
theorem split_localDim : localDim .B p = 2 := by
  let Q := markedFactor F hp
  let R := otherFactor F hp
  let e : Bool → PrimesOver .B p := fun b => if b then R.primeOver else Q.primeOver
  have dist : Q.primeOver ≠ R.primeOver :=
    fun h => split_primes_distinct F hp (congrArg Subtype.val h)
  have inj : Function.Injective e := by
    intro x y h
    cases x <;> cases y <;> simp [e,dist,Ne.symm dist] at *
  have onto : Function.Surjective e := by
    intro I
    rcases split_primes_above F hp I.val I.property.1 I.property.2 with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩
  rw [localDim,ite_eq_right (F.family.D.prime p hp).ne_zero,ite_eq_right (good_odd F hp),add_zero,
    ← Nat.card_congr (Equiv.ofBijective e ⟨inj,onto⟩)]
  rw [Nat.card_eq_fintype_card]
  decide

#print axioms inert_localDim
#print axioms split_localDim
end
end Seven.Tower.Uniform


