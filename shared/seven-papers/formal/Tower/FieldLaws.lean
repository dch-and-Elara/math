import Tower.FieldStandard
import Tower.SignedApplication

namespace Seven.Tower.Curves
open Primes Primes.Data Compare FixedField SignAction Jacobian Seven.Tower.Norm
open Seven.Tower.Isogeny Seven.Tower.Uniform Seven.Tower.RationalSites
open Seven.Tower.Ambient Seven.Tower.NormReview Seven.Descent Seven.Descent.Global
open Seven.Characters
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option maxHeartbeats 400000

/-- The scalar extension formula precedes all Selmer calculations. It is
required for any rational twist split by the field, on unrestricted
Kummer cohomology, with the same embedding of the original quartic. -/
structure Extension (V : Concrete) (Kum : KummerTheorem) (D : Data)
    (avoid : ¬D.good 85121) (S : StepLaws D) where
  e : ∀ m, TopCoordinate D m
  branch : ∀ m, ((e m) (connect (W D m)
      (ptEq D m (S.branch (m+2) 1 one_ne_zero).W))).toMul =
      cl (D.twistedRoot (m+2) (modelPoint originalEmbedding) (algebraMap ℚ (D.K (m+2)) 1))
  natural : ∀ (m : ℕ) (a : Cube (m+2)) (d : ℚ) (hd : d ≠ 0)
      (eq : d = D.twist a) (x : H (left d)),
      e m (raiseH avoid eq x) =
        Additive.ofMul (sqMap (D.embed (m+2) originalEmbedding)
          ((V.leftChart Kum d hd).squareclasses x).toMul)
  duality : ∀ m, Seven.Tower.CT.CubeLaw Jacobian.geometric (signature D (m+2))

variable {V : Concrete} {Kum : KummerTheorem} (C : Charts V Kum)
  (I : Signed.Involutions) (aux : AuxEvaluation (V:=V) (Kum:=Kum) I)
  (ap : AP C I) {B : Built} (F : FullPrimeFamily B)
  (A : CompletionArithmetic) (P : PlacesData C) (S : StepLaws (data F))
  (e : Extension V Kum (data F) F.family.avoid S)

def Extension.install (e : Extension V Kum (data F) F.family.avoid S) :
    BaseChange (benchmark C I aux ap F A P) (S.geometry.toGeometry V) where
  e := e.e
  branch := e.branch
  natural m u v a eq x := by
    have he := e.natural m a (scalar (data F) u v) (scalar_ne _ _ _) eq x
    cases u <;> cases v <;> exact he
  duality := e.duality

/-- One choice of the Picard identifications is shared by the three
descent comparisons and the twisted AP pairing. -/
structure RealizationData (Kum : KummerTheorem) where
  V : Concrete
  charts : Charts V Kum
  involution : Signed.Involutions
  aux : AuxEvaluation (V:=V) (Kum:=Kum) involution
  ct : Pairing.Comparison charts involution
  places : PlacesData charts

theorem fromLaws (Z : RealizationData Kum) (A : CompletionArithmetic)
    (abs : RationalCompletions) (rel : RelativeCompletions)
    (e : Extension Z.V Kum (data F) F.family.avoid S)
    (outside : ∀ s hx hy, Pairing.GoodRows (Z.ct.application s hx hy)) :
    (∀ s, Z.charts.MarkedPair s) ∧ FieldStatement abs :=
  standard Z.charts Z.involution Z.aux (Z.ct.compare outside) F A Z.places S abs rel
    (Extension.install _ _ _ _ _ _ _ _ e)

end
#print axioms Extension.install
#print axioms fromLaws
end Seven.Tower.Curves
