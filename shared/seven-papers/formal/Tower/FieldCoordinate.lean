import Tower.FieldRestriction

namespace Seven.Tower.Curves
open Primes Primes.Data Compare FixedField SignAction Jacobian Seven.Tower.Norm
open Seven.Tower.Isogeny Seven.Tower.Uniform Seven.Tower.RationalSites
open Seven.Tower.Ambient Seven.Tower.NormReview Seven.Descent Seven.Descent.Global
open Seven.Characters
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option maxHeartbeats 400000

/-- Input over the extension field, before comparing with the four marked twists.
Only the identity entry of a two-torsion cocycle is used to read its labels. -/
structure Upper (V : Concrete) (D : Data) (S : StepLaws D) where
  e : ∀ m, TopCoordinate D m
  points : ∀ m (x : J D (m+2) 1),
    e m (connect (W D m) (ptEq D m x)) = (S.branch (m+2) 1 one_ne_zero).κ x
  read : ∀ m, ReadAtZero V D m (e m)
  duality : ∀ m, Seven.Tower.CT.CubeLaw Jacobian.geometric (signature D (m+2))

def Upper.toExtension {V : Concrete} {D : Data} {S : StepLaws D}
    (U : Upper V D S) (Kum : KummerTheorem) (avoid : ¬D.good 85121) :
    Extension V Kum D avoid S where
  e := U.e
  branch m := by
    rw [U.points]
    exact (S.branch (m+2) 1 one_ne_zero).evaluation
  natural m := natural_from_component V D m Kum avoid (U.e m) (U.read m)
  duality := U.duality

end
#print axioms Upper.toExtension
end Seven.Tower.Curves
