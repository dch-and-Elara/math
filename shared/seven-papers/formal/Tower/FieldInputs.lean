import Tower.FieldUnit
import Tower.QuarticLocal

namespace Seven.Tower.Curves
open Primes Primes.Data Compare FixedField SignAction Jacobian Seven.Tower.Norm
open Seven.Tower.Isogeny Seven.Tower.Uniform Seven.Tower.RationalSites
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- Field-level point, isogeny and reduction theory, before applying
the arithmetic rules for this particular tower. -/
structure StepTheory (D : Data) where
  branch : ∀ (n : ℕ) (d : ℚ), d ≠ 0 →
    PointModel D n (modelPoint originalEmbedding) (algebraMap ℚ (D.K n) d) (J D n d)
  cassels : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) → CasselsLaw D n d
  product : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) →
    Seven.Tower.CT.QuadraticLaw (actual D n d) (D.stepSign n)
  fields : FiniteCompletions D
  reduction : GoodReductionRules D fields

variable {V : Concrete} {Kum : KummerTheorem} {C : Charts V Kum}

def StepTheory.install {D : Data} (S : StepTheory D)
    (A : CompletionArithmetic) (Q : QuarticLocal.KummerTheory)
    (units : GoodUnits C) (records : RecordedComparison C D) : StepLaws D where
  branch := S.branch
  cassels := S.cassels
  product := S.product
  localRules := {
    fields := S.fields
    good := S.reduction
    quartic := QuarticRules.ofStandard D A.decomposition S.fields.degreeOne Q
    old := records.rules units.toInert }

end
#print axioms StepTheory.install
end Seven.Tower.Curves
