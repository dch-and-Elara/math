import Tower.NormPlacesKummer
import Tower.NormCheckedEvaluation

namespace Seven.Tower.Norm
open Primes Jacobian Seven.Descent Seven.Descent.Global
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- Rational-place Kummer data with the odd-degree geometric point
formulas on the twists t and t*r. The local half-point comparison,
kernel, doubling indices, and good-reduction unit clause retain
their existing meanings. No archive rows occur in these inputs. -/
structure RationalPointKummerChart (L : Local) (p : ℕ) (t r : ℤ) where
  K : SeedKummer (p := p) L
  indexL : (twice L.A).range.index = 2^dimension .J p
  indexR : (twice L.B).range.index = 2^dimension .J p
  kerL : K.k.ker = (twice L.A).range
  kerR : K.l.ker = (twice L.B).range
  pointL : LocalPointFormulas K.k t
  pointR : LocalPointFormulas K.l (t*r)
  goodUnit : ∀ {q : ℕ} {fs : List OddFactor} (eq : p = q+1)
    (frame : OddFrame .J (q+1) fs), fs.length = 1 →
    (∀ f ∈ fs, f.degree = 4 ∧ f.multiplicity = 1) →
    ¬ (p : ℤ) ∣ (2*3*11*71 : ℤ)*t → ∀ x,
      K.k x = 0 ∨ K.k x = (eq.symm ▸ (oddDecoder frame).read 2)

def RationalKummerChart.ofPointFormulas {L : Local} {p : ℕ} {t r : ℤ}
    (T : RationalPointKummerChart L p t r) (nt : t ≠ 0) (nr : r ≠ 0) :
    RationalKummerChart L p t r where
  K := T.K
  indexL := T.indexL
  indexR := T.indexR
  kerL := T.kerL
  kerR := T.kerR
  evalL := T.pointL.evaluates_of_eq nt
  evalR := T.pointR.evaluates_of_eq (mul_ne_zero nt nr)
  branchR := T.pointR.branch
  goodUnit := T.goodUnit

/-- At a rational real place or a finite place of ramification and
residue degree one, use the rational local models of the two twists.
The place and nonsplit character conditions are those of
`RationalKummerRules`. The witness adapter uses the point and
divisor-norm formulas of Stoll §4 via `LocalPointFormulas`.
Use `LocalPointFormulas.ofEtale` when the point groups have been
compared with the corresponding rational étale Kummer diagrams. -/
def RationalKummerRules.ofPointFormulas (D : Data)
    (chart : ∀ n p (v : D.AllPlaces n), RationalPlace D n p v → p = 0 ∨ p ∈ support →
      ∀ t r : ℤ, t ≠ 0 → r ≠ 0 → D.radicand n = r →
      (∃ g, D.stepSign n (placeRestrict D n v g) = true) →
      RationalPointKummerChart ((actual D n t).completion (D.stepSign n) v) p t r) :
    RationalKummerRules D where
  chart n p v rat rec t r nt nr rad sign :=
    RationalKummerChart.ofPointFormulas (chart n p v rat rec t r nt nr rad sign) nt nr

#print axioms RationalKummerChart.ofPointFormulas
#print axioms RationalKummerRules.ofPointFormulas
end
end Seven.Tower.Norm
