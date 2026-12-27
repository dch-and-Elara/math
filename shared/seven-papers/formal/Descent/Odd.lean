import Descent.RealRows
import Descent.ResiduePolynomial

namespace Seven.Descent

/-- Modulus polynomials in the quartic coordinate used in the descent archive. -/
def Side.intRootPolynomial : Side → IPoly
  | .J => [1, 4, -3, -2, 1]
  | .B => [-3, -6, 7, -2, 1]

open Seven.Mumford (QPoly)

/-- Distinct residual factors are kept once, with their actual multiplicities.
    Each factor comes with a proposed generator π from the global columns, and
    two divisibility certificates p/π and factor/π in the p-integral order. -/
structure OddFactor where
  factor : IPoly
  degree : ℕ
  multiplicity : ℕ
  bezoutFactor : IPoly
  bezoutFrobenius : IPoly
  uniformizer : QPoly
  overPrime : QPoly
  overFactor : QPoly
  nonsquare : IPoly

def OddFactor.frobeniusDifference (p : ℕ) (f : OddFactor) : IPoly :=
  IPoly.sub (IPoly.powRed p f.factor [0,1] (p ^ (f.degree / 2))) [0,1]

/-- A common positive denominator; the scale applied to each coefficient is exact. -/
def clearDen (g : Coefficients) : ℕ × IPoly :=
  let den := (g.map Rat.den).prod
  (den, g.map fun x => x.num * (den / x.den : ℕ))

def eulerBit (p degree : ℕ) (F unitPart : IPoly) : Option ℕ :=
  let e := IPoly.powRed p F unitPart (p^degree/2)
  if e = [1] then some 0
  else if e = [(p : ℤ)-1] then some 1
  else none

theorem eulerBit_sound {k : Type*} [Field k] [Fintype k] {x : k} {p degree bit : ℕ}
    {F u : IPoly} (hp : (p : k) = 0) (hp2 : ringChar k ≠ 2)
    (hcard : Fintype.card k = p^degree) (hx : IPoly.eval x F = 0)
    (hu : IPoly.eval x u ≠ 0) (h : eulerBit p degree F u = some bit) :
    bit ≤ 1 ∧ (IsSquare (IPoly.eval x u) ↔ bit = 0) := by
  rw [FiniteField.isSquare_iff hp2 hu, hcard]
  have he := IPoly.eval_powRed x p F u (p^degree/2) hp hx
  simp only [eulerBit] at h
  split at h
  · rename_i ht
    injection h with hb
    subst bit
    rw [ht] at he
    norm_num [IPoly.eval] at he
    exact ⟨by decide, by simp [he]⟩
  · split at h
    · rename_i ht
      injection h with hb
      subst bit
      rw [ht] at he
      norm_num [IPoly.eval, hp] at he
      have hneg : (-1 : k) ≠ 1 := by
        intro hh
        have hz : (2 : k) = 0 := by linear_combination -hh
        have hd := ringChar.dvd hz
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
        · exact one_ne_zero (by exact_mod_cast (ringChar.spec k 1).2 (h1 ▸ dvd_rfl))
        · exact hp2 h2
      exact ⟨by decide, by simp [← he, hneg]⟩
    · contradiction

def integralAt (p : ℕ) (g : QPoly) : Bool :=
  g.all fun c => c.den % p != 0

def oddIdentity (a : Side) (u v : QPoly) : Bool :=
  decide (QPoly.trim (QPoly.remainder a.rootPolynomial (QPoly.sub u v)) = [])

theorem oddIdentity_sound {R : Type*} [CommRing R] [Algebra ℚ R] {a : Side}
    {u v : QPoly} {z : R} (hz : QPoly.eval z a.rootPolynomial = 0)
    (h : oddIdentity a u v = true) : QPoly.eval z u = QPoly.eval z v := by
  have hh := QPoly.verify z hz (q := []) (of_decide_eq_true h)
  exact sub_eq_zero.mp (by simpa using hh)

def OddFactor.check (a : Side) (p : ℕ) (f : OddFactor) : Bool :=
  let q := f.factor.map fun c => (c : ℚ)
  decide (1 ≤ f.degree ∧ f.degree ≤ 4 ∧ f.factor.length = f.degree + 1 ∧
    f.factor.getLastD 0 = 1 ∧ f.multiplicity > 0) &&
  (if f.degree = 1 then true else decide
    (IPoly.red p (IPoly.add (IPoly.mul f.bezoutFactor f.factor)
      (IPoly.mul f.bezoutFrobenius (f.frobeniusDifference p))) = [1])) &&
  [f.uniformizer, f.overPrime, f.overFactor].all (integralAt p) &&
  decide (IPoly.red p (IPoly.rem f.factor (clearDen f.uniformizer).2) = []) &&
  oddIdentity a [p] (QPoly.mul f.uniformizer f.overPrime) &&
  oddIdentity a q (QPoly.mul f.uniformizer f.overFactor) &&
  decide (eulerBit p f.degree f.factor f.nonsquare = some 1)

structure OddPlace where
  side : Side
  prime : ℕ
  factors : List OddFactor

def OddPlace.check (a : OddPlace) : Bool :=
  let factors := a.factors.flatMap fun f => List.replicate f.multiplicity f.factor
  decide (2 < a.prime ∧ (a.factors.map (fun f => IPoly.red a.prime f.factor)).Nodup) &&
  a.factors.all (OddFactor.check a.side a.prime) &&
  decide (IPoly.red a.prime (factors.foldl IPoly.mul [1]) =
    IPoly.red a.prime a.side.intRootPolynomial)

/-- The unit part is g itself unless a positive power of π has been removed.
    The square root certificate uses the cleared numerator times its denominator,
    which differs from the unit by the square of that denominator. -/
structure OddValue where
  division : Option (ℕ × QPoly)
  bit : Bool
  root : IPoly

def OddValue.residueCheck (p : ℕ) (f : OddFactor) (g : QPoly) (v : OddValue) : Bool :=
  let (den,c) := clearDen g
  let residue := IPoly.red p (IPoly.rem f.factor (IPoly.scale den c))
  let sq := IPoly.mulRed p f.factor v.root v.root
  decide (den % p ≠ 0 ∧ residue ≠ [] ∧
    residue = if v.bit then IPoly.mulRed p f.factor f.nonsquare sq else sq)

def OddValue.getMask (a : OddPlace) (f : OddFactor) (g : QPoly) (v : OddValue) : Option ℕ :=
  let (e,u) := v.division.getD (0,g)
  if (v.division.isNone || oddIdentity a.side g (QPoly.mul (QPoly.pow f.uniformizer e) u)) &&
      v.residueCheck a.prime f u then
    some (e%2 + 2*v.bit.toNat)
  else none

theorem OddValue.normalized {R : Type*} [CommRing R] [Algebra ℚ R]
    {a : OddPlace} {f : OddFactor} {g : QPoly} {v : OddValue} {z : R}
    (hz : QPoly.eval z a.side.rootPolynomial = 0) {m : ℕ} (h : v.getMask a f g = some m) :
    ∃ e u, QPoly.eval z g = QPoly.eval z f.uniformizer ^ e * QPoly.eval z u ∧
      v.residueCheck a.prime f u = true ∧ m = e%2 + 2*v.bit.toNat := by
  cases hd : v.division with
  | none =>
    simp [getMask, hd] at h
    exact ⟨0,g,by simp,h.1,by simpa using h.2.symm⟩
  | some pair =>
    obtain ⟨e,u⟩ := pair
    simp [getMask, hd] at h
    exact ⟨e,u,by simpa using oddIdentity_sound hz h.1.1,h.1.2,h.2.symm⟩

def oddProductMask (a : OddPlace) (g : QPoly) :
    List OddFactor → List OddValue → Option ℕ
  | [], [] => some 0
  | f::fs, c::cs => do
    let b ← c.getMask a f g
    let bs ← oddProductMask a g fs cs
    return b + 4*bs
  | _,_ => none

def oddMasks (a : OddPlace) : List QPoly → List (List OddValue) → Option (List ℕ)
  | [], [] => some []
  | g::gs, c::cs => do
    let b ← oddProductMask a g a.factors c
    let bs ← oddMasks a gs cs
    return b::bs
  | _,_ => none

structure OddRow where
  witnesses : List (List OddValue)
  generators : List (List OddValue)
  labels : List (List OddValue)

def OddRow.masks (c : OddRow) (a : OddPlace) (r : Run) (row : LocalRow) :
    Option (List ℕ × List ℕ × List ℕ) := do
  let ws ← oddMasks a (row.witnesses.map
    (Witness.representativeCoeffs r.twist r.side.theta)) c.witnesses
  let gs ← oddMasks a r.generators c.generators
  let ls ← oddMasks a r.labels c.labels
  return (ws,gs,ls)

def OddRow.projectCheck (c : OddRow) (a : OddPlace) (r : Run) (row : LocalRow) : Bool :=
  decide (a.side = r.side ∧ a.prime = row.place ∧ a.factors.length = row.dimension) &&
    match c.masks a r row with
    | some (ws,gs,ls) => row.projectCheck ws gs ls
    | none => false

theorem OddRow.projectCheck_sound {c : OddRow} {a : OddPlace} {r : Run} {row : LocalRow}
    (h : c.projectCheck a r row = true) :
    a.prime = row.place ∧ a.factors.length = row.dimension ∧
      ∃ ws gs ls, c.masks a r row = some (ws,gs,ls) ∧ Projected row ws gs ls := by
  obtain ⟨hm,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,hp,hd⟩ := of_decide_eq_true hm
  refine ⟨hp,hd,?_⟩
  cases ha : c.masks a r row with
  | none => simp [ha] at hc
  | some triple =>
    obtain ⟨ws,gs,ls⟩ := triple
    exact ⟨ws,gs,ls,rfl,LocalRow.projectCheck_sound (by simpa [ha] using hc)⟩

end Seven.Descent
