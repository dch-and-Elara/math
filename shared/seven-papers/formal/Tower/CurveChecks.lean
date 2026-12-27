import Tower.SignedComparison
import Tower.PacketFamily
import Tower.IsogenySeed
import Tower.CurveModel
import Tower.NormPlacesProfiles

namespace Seven.Tower.Curves
open Seven.Tower.Primes Seven.Tower.FixedField Seven.Tower.Uniform Seven.Tower.Ambient
open Seven.Tower.Isogeny Seven.Tower.Compare Seven.Tower.Jacobian
noncomputable section

lemma scalar_ne (D : Data) (u v : Bool) : scalar D u v ≠ 0 := by
  rw [(seed_eq D u v).1]
  exact Int.cast_ne_zero.mpr (by cases u <;> cases v <;> decide +kernel)

variable (V : Concrete) (Kum : KummerTheorem)

/-- Point and Kummer theorems, indexed by nonzero rational twists. -/
structure Charts where
  fgJ : ∀ d : ℚ, d ≠ 0 → Module.Finite ℤ (Points (left d))
  fgB : ∀ d : ℚ, d ≠ 0 → Module.Finite ℤ (Points (right d))
  j : ∀ (d : ℚ) (hd : d ≠ 0) (n : ℤ), d = n → EtaleChecks (twisted_compatible d) .J
    n (V.leftChart Kum d hd).squareclasses
  b : ∀ (d : ℚ) (hd : d ≠ 0) (n : ℤ), d = n → EtaleChecks (RicNeighbor.twisted_compatible d) .B
    n (V.rightChart Kum d hd).squareclasses
  q : ∀ d : ℚ, d ≠ 0 → Seven.Tower.CT.Form (left d).Classes
  p : ∀ d : ℚ, d ≠ 0 → Seven.Tower.CT.Form (right d).Classes
  adj : ∀ (d : ℚ) (hd : d ≠ 0) y x, (p d hd).b y ((V.duality d).f.push x) =
    (q d hd).b ((V.duality d).g.push y) x

variable {V Kum} (C : Charts V Kum)

def Charts.atSeed (D : Data) (u v : Bool) : SeedWithMaps D u v :=
  let hd := scalar_ne D u v
  V.seedFromChecks Kum D u v hd (C.fgJ _ hd) (C.fgB _ hd)
    (C.j _ hd _ (seed_eq D u v).1) (C.b _ hd _ (seed_eq D u v).2)

def Charts.polar (D : Data) (u v : Bool) : (C.atSeed D u v).seed.Polarized :=
  let hd := scalar_ne D u v
  (C.atSeed D u v).polarized (C.q _ hd) (C.p _ hd) (C.adj _ hd)

variable {B : Built} (F : FullPrimeFamily B)

structure GroundRules where
  involution : Signed.Involutions
  pair : ∀ u v, ∀ h : (u || v) = true, Signed.Rules involution
    (C.atSeed F.family.D u v).seed h (C.polar F.family.D u v)
  localSystem : System F (C.atSeed F.family.D false false).seed

variable {C F}
def GroundRules.ground (R : GroundRules C F) : Ground F where
  models u v := (C.atSeed F.family.D u v).seed
  dual u v _ := C.polar F.family.D u v
  evaluation u v h := Signed.from_signs R.involution _ _ _ (R.pair u v h)
  packet := R.localSystem.packet

open Seven.Tower.Norm

structure LocalRules (D : Data) where
  fields : FiniteCompletions D
  good : GoodReductionRules D fields
  quartic : QuarticRules D
  old : RationalKummerRules D

theorem LocalRules.places (L : LocalRules F.family.D) (stage : Stages F.family.D) :
    ∀ m, Places F.family.D m :=
  places_from_stage F.family F.residues L.fields L.good L.quartic L.old stage

theorem atAllHeights (abs : RationalCompletions) (rel : RelativeCompletions)
    (G : Geometry F.family.D) (L : LocalRules F.family.D) (R : GroundRules C F)
    (H : Heights R.ground) : Statement :=
  assemble abs rel G (LocalRules.places (F:=F) L) R.ground H

end
#print axioms atAllHeights
end Seven.Tower.Curves
