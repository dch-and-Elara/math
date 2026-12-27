import Tower.FieldCharts
import Tower.UniformSystemCompletion

namespace Seven.Tower.Curves
open Primes Primes.Data Compare FixedField SignAction
open Seven.Tower.Isogeny Seven.Tower.Pairing Seven.Tower.Uniform
noncomputable section

def sequence (ram : RamificationRules) (ray : NarrowRayExistence)
    (hilbert : HilbertSymbols) (ch : Chebotarev) : FullPrimeFamily (build ram ray hilbert) :=
  chooseFullFamily _ hilbert.charts ch

variable {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum)
  (I : Signed.Involutions) (aux : AuxEvaluation (V:=V) (Kum:=Kum) I)
  (ap : AP C I) {B : Built} (F : FullPrimeFamily B)
  {T : SeedModel (data F) false false} (R : SystemCompletionInput F T)
  (P : FieldGeometry (data F))

abbrev ground := start C I F aux ap R.toSystem

/-- The four original test pairs and all levels, on the same initial data.
The field predicates use the full groups, with no bound on the cocycles. -/
theorem family (abs : RationalCompletions) (rel : RelativeCompletions)
    (L : LocalRules (data F))
    (bc : BaseChange (ground C I aux ap F R) (P.toGeometry V)) :
    (∀ s, C.MarkedPair s) ∧ FieldStatement abs :=
  ⟨four C I aux ap, allFields abs (ground C I aux ap F R)
    (NormReview.quadraticFromGeometry abs rel (P.toGeometry V) L.fields L.good L.quartic L.old)
    bc.heights⟩

end
#print axioms sequence
#print axioms family
end Seven.Tower.Curves
