import Descent.RealRows
import Descent.ResiduePolynomial

namespace Seven.Descent

open Seven.Mumford (QPoly)

/-- At 2 the B equation is expressed in an integral generator with odd
    power-basis index. The original B coordinate need not be integral as a basis. -/
def Side.dyadicModel : Side → IPoly
  | .J => [1,4,-3,-2,1]
  | .B => [-11,18,-11,0,1]

def Side.dyadicGenerator : Side → QPoly
  | .J => [0,1]
  | .B => [-5/2,4,-1,1/2]

def Side.dyadicUniformizer : Side → QPoly
  | .J => [-1,-1,1]
  | .B => [-1/2,1/2,-1/2]

def modEight (g : Coefficients) : Option IPoly :=
  (collect (fun z => if z.den % 2 = 0 then none
    else some ((z.num * z.den : ℤ) % 8)) g).map IPoly.trim

def dyadicResidueUnit (a : IPoly) : Bool :=
  decide (IPoly.red 2 (IPoly.rem [1,1,1] a) ≠ [])

/-- Squaring modulo 8 only requires each of the four inputs modulo 4. -/
theorem square_mod_eight {R : Type*} [CommRing R] (x y : R) :
    (8 : R) ∣ (x+4*y)^2 - x^2 := by
  exact ⟨x*y+2*y^2, by ring⟩

def residueVectors : List IPoly :=
  (List.range 256).map fun n => ([n%4,n/4%4,n/16%4,n/64%4] : List ℕ).map (fun m => (m : ℤ))

def unitSquareResidues (F : IPoly) : List IPoly :=
  ((residueVectors.filter dyadicResidueUnit).map
    (fun u => IPoly.mulRed 8 F u u)).eraseDups

def unitProducts (F : IPoly) (gs : List IPoly) : List IPoly :=
  gs.foldl (fun acc u => acc ++ acc.map (IPoly.mulRed 8 F u)) [[1]]

structure DyadicPlace where
  side : Side
  squares : List IPoly
  unitBasis : List IPoly

def DyadicPlace.check (a : DyadicPlace) : Bool :=
  let F := a.side.dyadicModel
  let group := unitProducts F a.unitBasis
  decide (a.squares = unitSquareResidues F ∧ a.unitBasis.length = 5 ∧ group.Nodup ∧ group.length = 32 ∧ a.squares.length = 96) &&
    (a.unitBasis.all dyadicResidueUnit &&
      group.all (fun u => decide (u = [1] ∨ u ∉ a.squares)))

structure DyadicValue where
  exponent : ℕ
  unitCoeffs : Coefficients
  unitBits : ℕ

def DyadicValue.identityCheck (a : Side) (g : Coefficients) (c : DyadicValue) : Bool :=
  decide (QPoly.trim (QPoly.remainder a.rootPolynomial
    (QPoly.sub g (QPoly.mul (QPoly.pow a.dyadicUniformizer c.exponent)
      (QPoly.comp c.unitCoeffs a.dyadicGenerator)))) = [])

theorem DyadicValue.identity_sound {R : Type*} [CommRing R] [Algebra ℚ R] {a : Side}
    {g : Coefficients} {c : DyadicValue} {x : R} (hx : QPoly.eval x a.rootPolynomial = 0)
    (h : c.identityCheck a g = true) :
    QPoly.eval x g = QPoly.eval x a.dyadicUniformizer ^ c.exponent *
      QPoly.eval (QPoly.eval x a.dyadicGenerator) c.unitCoeffs := by
  have hh := QPoly.verify x hx (q := []) (of_decide_eq_true h)
  exact sub_eq_zero.mp (by simpa [QPoly.eval_comp] using hh)

def DyadicValue.getMask (a : DyadicPlace) (g : Coefficients) (c : DyadicValue) : Option ℕ := do
  if !c.identityCheck a.side g then none else
    let u ← modEight c.unitCoeffs
    if !dyadicResidueUnit u then none else
      let candidates := unitProducts a.side.dyadicModel a.unitBasis
      let v ← candidates[c.unitBits]?
      if IPoly.mulRed 8 a.side.dyadicModel u v ∈ a.squares
        then return c.exponent % 2 + 2*c.unitBits
        else none

def allMasks (a : DyadicPlace) : List Coefficients → List DyadicValue → Option (List ℕ)
  | [], [] => some []
  | g::gs, c::cs => do
    let b ← c.getMask a g
    let bs ← allMasks a gs cs
    return b::bs
  | _, _ => none

structure DyadicRow where
  witnessValues : List DyadicValue
  generatorValues : List DyadicValue
  labelValues : List DyadicValue

def DyadicRow.masks (c : DyadicRow) (a : DyadicPlace) (r : Run) (row : LocalRow) :
    Option (List ℕ × List ℕ × List ℕ) := do
  let ws ← allMasks a (row.witnesses.map
    (Witness.representativeCoeffs r.twist r.side.theta)) c.witnessValues
  let gs ← allMasks a r.generators c.generatorValues
  let ls ← allMasks a r.labels c.labelValues
  return (ws,gs,ls)

def DyadicRow.check (c : DyadicRow) (a : DyadicPlace) (r : Run) (row : LocalRow) : Bool :=
  decide (row.place = 2 ∧ r.side = a.side ∧ row.dimension = 3) &&
    match c.masks a r row with
    | some (ws,gs,ls) => row.projectCheck ws gs ls
    | none => false

theorem DyadicRow.check_sound {c : DyadicRow} {a : DyadicPlace} {r : Run} {row : LocalRow}
    (h : c.check a r row = true) :
    row.place = 2 ∧ row.dimension = 3 ∧
      ∃ ws gs ls, c.masks a r row = some (ws,gs,ls) ∧ Projected row ws gs ls := by
  obtain ⟨hf,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2,_,hd⟩ := of_decide_eq_true hf
  refine ⟨h2,hd,?_⟩
  cases hm : c.masks a r row with
  | none => simp [hm] at hp
  | some triple =>
    obtain ⟨ws,gs,ls⟩ := triple
    exact ⟨ws,gs,ls,rfl,LocalRow.projectCheck_sound (by simpa [hm] using hp)⟩

end Seven.Descent
