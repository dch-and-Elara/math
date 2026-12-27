import Tower.NormReviewAssembly
import Tower.NormReviewBound
import Tower.HighestFactors

namespace Seven.Tower.Curves
open Primes Primes.Data Jacobian Compare RationalSites Seven.Characters Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global Seven.Tower.Ambient Seven.Tower.NormReview
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

/-- Simultaneous assertions about the cohomology of the fields themselves.
The bound for the sum is on the whole subgroup, not only individual images. -/
def Level (abs : RationalCompletions) (D : Data) (avoid : ¬D.good 85121) (m : ℕ) : Prop :=
  let T := FieldSha (D.K (m+2))
  FieldConclusion abs m D avoid ∧
  (∃ H : AddSubgroup T, (∀ h : H, (2^(m+3) : ℕ) • h = 0) ∧
     Nonempty (T ≃+ (ZMod (2^(m+4)) × ZMod (2^(m+4))) × H)) ∧
  (∀ E : Proper D (m+2), ∀ x : FieldSha (subfield E), (2^(m+3) : ℕ) • x = 0) ∧
  (∀ x : T, x ∈ fieldOld D (m+2) avoid abs → (2^(m+3) : ℕ) • x = 0)

def FieldStatement (abs : RationalCompletions) : Prop :=
  ∃ D : Data, D.P 0 = 797 ∧ D.Q 0 = 1181 ∧
  ∃ avoid : ¬D.good 85121, (∀ m, Level abs D avoid m) ∧
    ∀ lower : ℕ, ∃ (m : ℕ) (x : FieldSha (D.K (m+2))),
      Module.rank ℤ ↥(rationalOver (D.K (m+2))) = 0 ∧
      lower < addOrderOf x ∧ addOrderOf x = 4 * Module.finrank ℚ (D.K (m+2)) ∧
      x ∉ fieldOld D (m+2) avoid abs

variable {B : FixedField.Built} {F : Uniform.FullPrimeFamily B}

theorem toLevel {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {b : SignAction.FieldInputs N} {P : Uniform.PrimeFamily b} {m : ℕ}
    (abs : RationalCompletions) (A : Rational P m) (T : Quadratic P.D m)
    (lev : FieldConclusion abs m P.D P.avoid) : Level abs P.D P.avoid m := by
  letI : Finite (FieldSha (P.D.K (m+2))) :=
    Nat.finite_of_card_ne_zero (lev.2.2.1.trans_ne (by positivity))
  have factors := highest_two_cyclic_factors (A := FieldSha (P.D.K (m+2))) m
    lev.2.2.2.1 (Classical.choice lev.2.2.2.2.1)
  exact ⟨lev,factors,subfield_bound abs A T,fieldOld_bound abs A T⟩

theorem allFields (abs : RationalCompletions) (A : Ground F)
    (T : ∀ m, Quadratic (data F) m) (H : Heights A) : FieldStatement abs := by
  have h (m : ℕ) : Conclusion (data F) F.family.avoid m :=
    atHeight (A.rational m) (T m) (Seven.Tower.CT.atTop (H.duality m)) (H.input m)
  refine ⟨data F,F.family.D.zero,F.family.D.one,F.family.avoid,?_,
    field_unbounded (data F) F.family.avoid abs h⟩
  intro m
  exact toLevel abs (A.rational m) (T m) (fieldConclusion (data F) F.family.avoid abs m (h m))

/-- The branch evaluation and scalar extension for the étale coordinate
are stated before descent, for the whole Kummer group. -/
structure BaseChange (G : Ground F) (A : Geometry (data F)) where
  e : ∀ m, TopCoordinate (data F) m
  branch : ∀ m, ((e m) (connect (W (data F) m)
      (ptEq (data F) m (A.branch (m+2) 1 one_ne_zero).W))).toMul =
      cl ((data F).twistedRoot (m+2) (modelPoint originalEmbedding) (algebraMap ℚ ((data F).K (m+2)) 1))
  natural : ∀ (m : ℕ) (u v : Bool) (a : Cube (m+2))
      (eq : scalar (data F) u v = (data F).twist a) (x : H (left (scalar (data F) u v))),
      e m (raiseH F.family.avoid eq x) =
        Additive.ofMul (sqMap (seedEmbed (data F) m u v) (toClass (G.models u v).old.Jmap.descent x))
  duality : ∀ m, Seven.Tower.CT.CubeLaw geometric (signature (data F) (m+2))

def BaseChange.heights {G : Ground F} {A : Geometry (data F)}
    (e : BaseChange G A) : Heights G :=
  heightsOfCoordinates G A e.e e.branch e.natural e.duality

end
#print axioms allFields
#print axioms BaseChange.heights
end Seven.Tower.Curves
