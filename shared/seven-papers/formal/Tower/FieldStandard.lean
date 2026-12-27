import Tower.FieldFamily
import Tower.UniformStandardSystem
import Tower.OrbitContinuity

namespace Seven.Tower.Curves
open Primes Primes.Data Compare FixedField SignAction Jacobian Norm
open Seven.Tower.Isogeny Seven.Tower.Uniform Seven.Tower.RationalSites
noncomputable section
attribute [local instance] Primes.Data.normNumberField

structure StepLaws (D : Data) where
  branch : ∀ (n : ℕ) (d : ℚ), d ≠ 0 →
    PointModel D n (modelPoint originalEmbedding) (algebraMap ℚ (D.K n) d) (J D n d)
  cassels : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) → CasselsLaw D n d
  product : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) →
    Seven.Tower.CT.QuadraticLaw (actual D n d) (D.stepSign n)
  localRules : LocalRules D

def StepLaws.geometry {D : Data} (S : StepLaws D) : FieldGeometry D :=
  ⟨orbit_lc,S.branch,S.cassels,S.product⟩

variable {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum)

/-- All prime sets and marked places will use the same coordinates. -/
structure PlacesData where
  j : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (Ambient.left t).Classes
  b : ∀ t : ℚ, t ≠ 0 → Diagonal.Reduced (Ambient.right t).Classes
  oldJ : RecordedClosedPoints (C.standard j b).j
  oldB : RecordedClosedPoints (C.standard j b).b
  fresh : FreshKummerTheorem (C.standard j b)

variable {C}
def PlacesData.uniform (P : PlacesData C) : StandardSystemGeometry :=
  ⟨C.standard P.j P.b,P.oldJ,P.oldB,P.fresh⟩

variable (C) (I : Signed.Involutions) (aux : AuxEvaluation (V:=V) (Kum:=Kum) I)
  (ap : AP C I) {B : Built} (F : FullPrimeFamily B)
  (A : CompletionArithmetic) (P : PlacesData C) (S : StepLaws (data F))

abbrev benchmark := ground C I aux ap F (SystemCompletionInput.ofStandard F A P.uniform)

theorem standard (abs : RationalCompletions) (rel : RelativeCompletions)
    (bc : BaseChange (benchmark C I aux ap F A P) (S.geometry.toGeometry V)) :
    (∀ s, C.MarkedPair s) ∧ FieldStatement abs :=
  family C I aux ap F (SystemCompletionInput.ofStandard F A P.uniform) S.geometry abs rel S.localRules bc

end
#print axioms standard
end Seven.Tower.Curves
