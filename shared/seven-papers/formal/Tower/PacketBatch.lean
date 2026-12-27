import Tower.PacketCharts
import Tower.PacketProduct
import Tower.PacketOld
import Tower.UniformSameType

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.SignAction (nonsquare)
noncomputable section

variable {B : Built} (F : FullPrimeFamily B)
  (EJ : OldEvaluation .J) (EB : OldEvaluation .B)
  (u v : Bool) {n : ℕ} (f : Index n → ℕ) (d : ℤ) (t : ℚ)
  (good : ∀ i, F.family.D.good (f i))

/-- Coordinates at a finite collection of distinct good primes. The index
formula concerns multiplication by two on the local point group. -/
structure PacketBatch where
  twist_eq : (d : ℚ) = t
  I : Input t
  j : Etale (twisted_compatible t) .J d
  b : Etale (RicNeighbor.twisted_compatible t) .B d
  jOld : ∀ l, j.oldImage l = EJ.image d l
  bOld : ∀ l, b.oldImage l = EB.image d l
  J : ∀ i, Fresh j (f i) Coord
  H : ∀ i, Fresh b (f i) SplitCoord
  jl : ∀ i, (J i).restrict =
    (ordChar (F.family.inert _ (good i))).prod (atNorm F (good i) .J)
  jsize : ∀ i, (twice (LocalPts (left t) (place ⟨f i,.inr (J i).prime⟩))).range.index = 2
  coords : ∀ i, BCoordinates (fun j => F.family.split _ (good j)) i
  bl : ∀ i, (H i).restrict = (coords i).map
  bsize : ∀ i, (twice (LocalPts (right t) (place ⟨f i,.inr (H i).prime⟩))).range.index = 4
  norm : ∀ i, (coords i).normUnit = atNorm F (good i) .B
  residue : ∀ i (x : O .B), ¬ F.family.gen (f i) ∣ x →
    (coords i).unit false (image x) =
      tok (nonsquare (FirstPair.principal (F.family.gen (f i))) x)

namespace PacketBatch
variable {F EJ EB u v f d t good}
-- The support is determined by the base twist, separately from new primes.
variable (A : PacketBatch F EJ EB f d t good)
  (bch : Batch (oldPlaces u v) f)
  (abs : d.natAbs = (baseTwist u v).natAbs * ∏ j, f j)

abbrev jGeom (u v : Bool) := A.j.uniform (valid_oldPlaces u v) A.J
abbrev bGeom (u v : Bool) := A.b.uniform (valid_oldPlaces u v) A.H

def jChart : JChart (A.jGeom u v) (fun i => F.family.inert _ (good i)) where
  unit i := atNorm F (good i) .J
  localize := A.jl
  bound i := le_of_eq ((A.J i).card.trans (A.jsize i))
  branch i := jBranch F (A.J i) (good i) (once bch i abs).1 (once bch i abs).2 (A.jl i)
  rational i j := by
    rw [atNorm,MonoidHom.comp_apply,norm_rat .J (bch.prime j),map_one]

def bChart (tr : ∀ i, ∃ l, traceCoord l ∈ (A.H i).image) :
    BChart (A.bGeom u v) (fun i => F.family.split _ (good i)) where
  coords := A.coords
  localize := A.bl
  l i := Classical.choose (tr i)
  bound i := le_of_eq ((A.H i).card.trans (A.bsize i))
  branch i := bBranch F good (A.H i) (once bch i abs).1 (once bch i abs).2
    (A.coords i) (A.bl i) (A.norm i) (A.residue i)
  trace i := Classical.choose_spec (tr i)

end PacketBatch
end
#print axioms PacketBatch.jChart
#print axioms PacketBatch.bChart
end Seven.Tower.Curves
