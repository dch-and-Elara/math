import Tower.NormReviewSha
import Tower.CurveModel
import Tower.NormPlacesProfiles
import Tower.PairingCharacters

namespace Seven.Tower.NormReview
open Primes Primes.Data Jacobian Curves Compare RationalSites Seven.Characters Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global Seven.Tower.Ambient
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- Orbit continuity for a twist follows from the untwisted action and the
locally constant quadratic character. -/
theorem actual_orbit (disc : ∀ x : Pic L, IsLocallyConstant fun g : Absolute => geometric.act g x)
    (D : Data) (n : ℕ) (d : ℚ) (x : Pic L) :
    IsLocallyConstant fun g : D.Gamma n => (actual D n d).act g x := by
  have h := ((Pairing.quadratic_character_lc d).prodMk (disc x)).comp
    (fun t : Bool × Pic L => if t.1 then -t.2 else t.2)
  have eq : (fun g : D.Gamma n => (actual D n d).act g x) =
      fun g => if character d g.val then -geometric.act g.val x else geometric.act g.val x := by
    funext g
    cases e : character d g.val <;> simp [actual,Coeff.signedAct,geometric,e]
  rw [eq]
  exact h.comp_continuous continuous_subtypeVal

def geometry (D : Data) (half : ∀ x : Pic L, ∃ y, y+y = x)
    (disc : ∀ x : Pic L, IsLocallyConstant fun g : Absolute => geometric.act g x)
    (branch : ∀ (n : ℕ) (d : ℚ), d ≠ 0 →
      PointModel D n (modelPoint originalEmbedding) (algebraMap ℚ (D.K n) d) (J D n d))
    (cassels : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) → CasselsLaw D n d)
    (product : ∀ (n : ℕ) (d : ℚ), d ≠ 0 → (∃ g, D.stepSign n g = true) →
      Seven.Tower.CT.QuadraticLaw (actual D n d) (D.stepSign n)) : Geometry D :=
  ⟨half,fun n d _ => actual_orbit disc D n d,branch,cassels,product⟩

abbrev TopCoordinate (D : Data) (m : ℕ) := H (W D m) ≃+ Additive (Sq (Etop D m))

/-- Recover the point Kummer homomorphism from the connecting map.
Only its value on the rational branch is supplied. -/
def quarticOfCoordinate {D : Data} {m : ℕ} (A : Geometry D) (e : TopCoordinate D m)
    (branch : (e (connect (W D m) (ptEq D m (A.branch (m+2) 1 one_ne_zero).W))).toMul =
      cl (D.twistedRoot (m+2) (modelPoint originalEmbedding) (algebraMap ℚ (D.K (m+2)) 1))) :
    Quartic D m where
  e := e
  pts := { A.branch (m+2) 1 one_ne_zero with
    κ := e.toAddMonoidHom.comp ((connect (W D m)).comp (ptEq D m).toAddMonoidHom)
    evaluation := branch }
  connect _ := rfl

private theorem ringHom_eq_of_theta {a : Side} {E : Type} [Field E] [Algebra ℚ E]
    {f g : K a →+* E} (eq : f (Global.theta a) = g (Global.theta a)) : f = g := by
  have h := AlgHom.ext_of_adjoin_eq_top
    (Algebra.adjoin_eq_top_of_intermediateField (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
      (theta_generates a)) (φ₁ := f.toRatAlgHom) (φ₂ := g.toRatAlgHom)
    (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ eq)
  exact congrArg AlgHom.toRingHom h

variable {B : FixedField.Built} {F : Uniform.FullPrimeFamily B}

def seedEmbed (D : Data) (m : ℕ) (u v : Bool) : K (oldJ u v).side →+* Etop D m :=
  (seedSideJ u v).symm ▸ D.embed (m+2) originalEmbedding

theorem seedEmbed_root (D : Data) (m : ℕ) (u v : Bool) :
    seedEmbed D m u v (Global.theta (oldJ u v).side) =
      D.alpha (m+2) (modelPoint originalEmbedding) := by
  cases u <;> cases v <;> exact Detection.root_match D (m+2) originalEmbedding

/-- Use one comparison with the canonical embedding of the original quartic.
All homomorphisms with the specified root agree with that embedding. -/
theorem rootOfSeedEmbed (G : Ground F) (m : ℕ) (u v : Bool) (a : Cube (m+2))
    (eq : scalar (data F) u v = (data F).twist a) (Q : Quartic (data F) m)
    (natural : ∀ x : H (left (scalar (data F) u v)),
      Q.e (raiseH F.family.avoid eq x) =
        Additive.ofMul (sqMap (seedEmbed (data F) m u v) (toClass (G.models u v).old.Jmap.descent x))) :
    Q.RootMap F.family.avoid eq (G.models u v).old.Jmap := by
  intro f hf x
  rw [ringHom_eq_of_theta (hf.trans (seedEmbed_root (data F) m u v).symm)]
  exact natural x

def heightsOfCoordinates (G : Ground F) (A : Geometry (data F))
    (e : ∀ m, TopCoordinate (data F) m)
    (branch : ∀ m, ((e m) (connect (W (data F) m)
      (ptEq (data F) m (A.branch (m+2) 1 one_ne_zero).W))).toMul =
      cl ((data F).twistedRoot (m+2) (modelPoint originalEmbedding) (algebraMap ℚ ((data F).K (m+2)) 1)))
    (natural : ∀ (m : ℕ) (u v : Bool) (a : Cube (m+2))
      (eq : scalar (data F) u v = (data F).twist a) (x : H (left (scalar (data F) u v))),
      e m (raiseH F.family.avoid eq x) =
        Additive.ofMul (sqMap (seedEmbed (data F) m u v) (toClass (G.models u v).old.Jmap.descent x)))
    (duality : ∀ m, Seven.Tower.CT.CubeLaw geometric (signature (data F) (m+2))) : Heights G where
  model m := quarticOfCoordinate A (e m) (branch m)
  root m u v a eq := rootOfSeedEmbed G m u v a eq _ (natural m u v a eq)
  duality := duality

theorem quadraticFromGeometry (abs : RationalCompletions) (rel : RelativeCompletions)
    (A : Geometry (data F)) (C : FiniteCompletions (data F)) (G : GoodReductionRules (data F) C)
    (Q : QuarticRules (data F)) (R : RationalKummerRules (data F)) (m : ℕ) : Quadratic (data F) m := by
  let E := curveComparison (data F) F.family.avoid abs rel
  exact (places_from_stage F.family F.residues C G Q R (A.stages E F.family.avoid) m).quadratic E F.family.avoid

theorem assemble (abs : RationalCompletions) (rel : RelativeCompletions)
    (A : Geometry (data F)) (C : FiniteCompletions (data F)) (G : GoodReductionRules (data F) C)
    (Q : QuarticRules (data F)) (R : RationalKummerRules (data F))
    (ground : Ground F) (heights : Heights ground) : Statement :=
  Curves.assemble (F := F) abs rel A (fun stage m => places_from_stage F.family F.residues C G Q R stage m)
    ground heights

theorem actualHeight (abs : RationalCompletions) (rel : RelativeCompletions)
    (A : Geometry (data F)) (C : FiniteCompletions (data F)) (G : GoodReductionRules (data F) C)
    (Q : QuarticRules (data F)) (R : RationalKummerRules (data F))
    (ground : Ground F) (heights : Heights ground) (m : ℕ) :
    FieldConclusion abs m (data F) F.family.avoid :=
  fieldConclusion (data F) F.family.avoid abs m
    (atHeight (ground.rational m) (quadraticFromGeometry abs rel A C G Q R m)
      (Seven.Tower.CT.atTop (heights.duality m)) (heights.input m))

end
#print axioms geometry
#print axioms heightsOfCoordinates
#print axioms quadraticFromGeometry
#print axioms actualHeight
end Seven.Tower.NormReview
