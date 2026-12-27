import Tower.PairingOutsideMove
import Tower.ExceptionalGlobal

/-! The geometric inputs for the full local Albanese–Picard formula.
The constructor ranges over odd twists with verified good models, and
the formula ranges over all graph pairs on each such twist. -/
namespace Seven.Tower.Pairing
open Polynomial RationalSites
noncomputable section

abbrev GoodPlace (p : ℕ) [hp : Fact p.Prime] := finitePlace p hp.out
abbrev GoodClosure (p : ℕ) [Fact p.Prime] := LocalClosure (GoodPlace p)

instance goodClosurePadic {p : ℕ} [Fact p.Prime] : Algebra ℚ_[p] (GoodClosure p) :=
  inferInstanceAs (Algebra (completion (GoodPlace p)) (GoodClosure p))

instance goodClosurePadicInt {p : ℕ} [Fact p.Prime] : Algebra ℤ_[p] (GoodClosure p) :=
  ((algebraMap ℚ_[p] (GoodClosure p)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

instance goodClosurePadicIntTower {p : ℕ} [Fact p.Prime] :
    IsScalarTower ℤ_[p] ℚ_[p] (GoodClosure p) := IsScalarTower.of_algebraMap_eq' rfl

instance goodClosureRatTower {p : ℕ} [Fact p.Prime] :
    IsScalarTower ℚ ℚ_[p] (GoodClosure p) :=
  inferInstanceAs (IsScalarTower ℚ (completion (GoodPlace p)) (GoodClosure p))

/-- Arithmetic hypotheses of the good odd model. The integral overlap is
`curve_glue`; the two smoothness tests range over every residue extension. -/
structure GoodCurveInput (p : ℕ) [Fact p.Prime] (d : ℚ) (a : ℤ_[p]ˣ) : Prop where
  odd : p ≠ 2
  lift_eq : ((a : ℤ_[p]) : ℚ_[p]) = algebraMap ℚ ℚ_[p] d
  finiteSmooth : ∀ {k : Type} [Field k] [Algebra (ZMod p) k] (x y : k),
    let δ := algebraMap (ZMod p) k (PadicInt.toZMod (a : ℤ_[p]))
    y^2 = δ*curveF x → 2*y ≠ 0 ∨ (derivative (neighborPolynomial δ)).eval x ≠ 0
  infinitySmooth : ∀ {k : Type} [Field k] [Algebra (ZMod p) k] (t z : k),
    let δ := algebraMap (ZMod p) k (PadicInt.toZMod (a : ℤ_[p]))
    z^2 = δ*curveInf t → 2*z ≠ 0 ∨ (derivative (infinityPolynomial δ)).eval t ≠ 0
  geomIntegral : ∀ {k : Type} [Field k] [Algebra (ZMod p) k],
    IsDomain (Neighbor (algebraMap (ZMod p) k (PadicInt.toZMod (a : ℤ_[p]))))

theorem PairSeed.goodCurveInput (s : PairSeed) {p : ℕ} [Fact p.Prime]
    (ho : ¬ p ∣ s.supportProduct) : GoodCurveInput p s.twist (s.outsideTwist ho) where
  odd := s.outside_odd ho
  lift_eq := s.outsideTwist_eq ho
  finiteSmooth x y h := by
    have h' := (s.good_affine_conditions ho x (s.outsideTwist ho) y h).1
    rwa [finite_derivative]
  infinitySmooth t z h := s.good_infinity_conditions ho (s.outsideTwist ho) t z h
  geomIntegral := good_fibre_domain (s.outsideTwist ho)

abbrev GoodQuadField {p : ℕ} [Fact p.Prime] (b : ℤ_[p]ˣ) :=
  QuadraticAlgebra ℚ_[p] ((b : ℤ_[p]) : ℚ_[p]) 0

abbrev GoodQuadUnits {p : ℕ} [Fact p.Prime] (b : ℤ_[p]ˣ) :=
  (QuadraticAlgebra ℤ_[p] (b : ℤ_[p]) 0)ˣ

def goodQuadUnitMap {p : ℕ} [Fact p.Prime] {b : ℤ_[p]ˣ}
    (i : GoodQuadField b →ₐ[ℚ] GoodClosure p) : GoodQuadUnits b →* (GoodClosure p)ˣ :=
  Units.map (i.toRingHom.comp (intQuadToPadic (b : ℤ_[p]))).toMonoidHom

def GoodQuadOverCompletion {p : ℕ} [Fact p.Prime] {b : ℤ_[p]ˣ}
    (i : GoodQuadField b →ₐ[ℚ] GoodClosure p) : Prop :=
  ∀ x : ℚ_[p], i (algebraMap ℚ_[p] _ x) = algebraMap (completion (GoodPlace p)) _ x

/-- Standard geometric constructions over the chosen quadratic DVR.
The data are independent of the Mumford inputs and the local AP class. -/
structure GoodAPGeometry {p : ℕ} [Fact p.Prime] (d : ℚ) {b : ℤ_[p]ˣ}
    [Fact (∀ r : ℚ_[p], r^2 ≠ ((b : ℤ_[p]) : ℚ_[p]) + 0*r)]
    (i : GoodQuadField b →ₐ[ℚ] GoodClosure p) where
  Residue : Type
  Divisor : Type
  Class : Type
  RationalFunction : Type
  Point : Type
  ResidueClass : Type
  [residueField : Field Residue]
  [residueAlgebra : Algebra (ZMod p) Residue]
  [divisorGroup : AddCommGroup Divisor]
  [classGroup : AddCommGroup Class]
  [functionGroup : CommGroup RationalFunction]
  [residueClassGroup : AddCommGroup ResidueClass]
  reduce : integralClosure ℤ_[p] (GoodClosure p) →+* Residue
  reduceBase : ∀ x : ℤ_[p], reduce (algebraMap ℤ_[p] _ x) = algebraMap (ZMod p) Residue (PadicInt.toZMod x)
  model : GoodDivisorModel Divisor Class (Option (Residue × Residue)) RationalFunction
  chart : GoodAffineCharts model (algebraMap ℚ (GoodQuadField b) d) i (algebraMap _ _) reduce
  evaluation : model.ClosedPointEvaluation Point (goodQuadUnitMap i)
  frobenius : Residue ≃ₐ[ZMod p] Residue
  redConjugate : ∀ z, model.redConjugate z = z.map (fun t => (frobenius t.1,frobenius t.2))
  systems : ∀ q (S : Set (Option (Residue × Residue))), S.Finite → S.Nonempty →
    model.redInfinity ∉ S → (∀ z, model.redConjugate z ∈ S ↔ z ∈ S) →
    Nonempty (model.LinearSystem q S)
  graphConjugate : ∀ U H : (GoodQuadField b)[X],
    model.conjugate (chart.affineDiv (curveGraph _ U H)) =
      chart.affineDiv (curveGraph _ (U.map (QuadraticAlgebra.starAlgEquiv.restrictScalars ℚ).toRingHom)
        (H.map (QuadraticAlgebra.starAlgEquiv.restrictScalars ℚ).toRingHom))
  infinityConjugate : model.conjugate model.infinity = model.infinity
  reducePic : Class →+ ResidueClass
  residueFrobenius : ResidueClass ≃+ ResidueClass
  picInvolutive : Function.Involutive model.picConjugate
  picConjugate : ∀ q, reducePic (model.picConjugate q) = residueFrobenius (reducePic q)
  lang : Function.Surjective (fun c : ResidueClass => residueFrobenius c-c)
  hensel : ∀ c, residueFrobenius (residueFrobenius c) = c → ∃ q, reducePic q = c
  double_surj : ∀ x ∈ reducePic.ker, ∃ y ∈ reducePic.ker, (2:ℕ) • y = x
  double_inj : ∀ x ∈ reducePic.ker, (2:ℕ) • x = 0 → x = 0

attribute [instance] GoodAPGeometry.residueField GoodAPGeometry.residueAlgebra
  GoodAPGeometry.divisorGroup GoodAPGeometry.classGroup GoodAPGeometry.functionGroup
  GoodAPGeometry.residueClassGroup

namespace GoodAPGeometry
variable {p : ℕ} [Fact p.Prime] {d : ℚ} {b : ℤ_[p]ˣ}
  [Fact (∀ r : ℚ_[p], r^2 ≠ ((b : ℤ_[p]) : ℚ_[p]) + 0*r)]
  {i : GoodQuadField b →ₐ[ℚ] GoodClosure p} (M : GoodAPGeometry d i)

def left (D : APGraphPair) (H : (GoodQuadField b)[X]) : M.Divisor :=
  M.chart.affineDiv (curveGraph _ (D.U (GoodQuadField b)) H)-2 • M.model.infinity

def right (D : APGraphPair) (H : (GoodQuadField b)[X]) : M.Divisor :=
  M.chart.affineDiv (curveGraph _ (D.Q (GoodQuadField b)) H)-2 • M.chart.affineDiv (curveGraph _ X 0)

def rightFunction (D : APGraphPair) : M.RationalFunction :=
  M.chart.polynomial (D.Q (GoodQuadField b)) / M.chart.polynomial (X^2)

/-- The AP formula for the moved divisor when the two local characters
coincide. At the nonidentity pair, the first cup evaluates at the
conjugate right divisor and the second uses the fixed right function. -/
def raw (D : APGraphPair) (H : (GoodQuadField b)[X]) (E : M.Divisor) (f : M.RationalFunction) :
    LocalTwoCochain (GoodPlace p) := fun g h =>
  (if (D.bitsAt _ g).1 && (D.bitsAt _ h).2 then
    (M.evaluation.eval f (M.right D (-H)) : GoodClosure p) else 1) /
  ((if (D.bitsAt _ g).2 && (D.bitsAt _ h).2 then
    (M.evaluation.eval (M.rightFunction D) E : GoodClosure p) else 1) *
    Jacobian.incl (GoodPlace p) (D.ε (rational.res _ g) (rational.res _ h)))

end GoodAPGeometry

/-- External universal inputs, with the choice of AP local classes fixed
by `P`. The second field is Poonen–Stoll §3.2 for general projective
divisors on the same curve. In particular it also gives the cocycle
identity. All divisor, function and support hypotheses are explicit. -/
structure CanonicalGoodAP {B : RelativeBrauer} {F : LocalBrauerComparison B} (P : AlgebraicCurveAP F) where
  geometry : ∀ (p : ℕ) [Fact p.Prime] (d : ℚ) [NeZero d] (a b : ℤ_[p]ˣ)
    [Fact (∀ r : ℚ_[p], r^2 ≠ ((b : ℤ_[p]) : ℚ_[p]) + 0*r)],
    GoodCurveInput p d a → Irreducible (X^2-C (PadicInt.toZMod (b : ℤ_[p])) : (ZMod p)[X]) →
    (i : GoodQuadField b →ₐ[ℚ] GoodClosure p) → GoodQuadOverCompletion i → GoodAPGeometry d i
  formula : ∀ (p : ℕ) [Fact p.Prime] (d : ℚ) [NeZero d] (a b : ℤ_[p]ˣ)
    [Fact (∀ r : ℚ_[p], r^2 ≠ ((b : ℤ_[p]) : ℚ_[p]) + 0*r)]
    (good : GoodCurveInput p d a) (unram : Irreducible (X^2-C (PadicInt.toZMod (b : ℤ_[p])) : (ZMod p)[X]))
    (i : GoodQuadField b →ₐ[ℚ] GoodClosure p) (hi : GoodQuadOverCompletion i) (D : APGraphPair),
    D.Global (neighborAPCurve d) → D.Sha (neighborAPCurve d) →
    (∀ g, (D.bitsAt (GoodPlace p) g).1 = (D.bitsAt (GoodPlace p) g).2) →
    (∀ g x, Jacobian.gal (GoodPlace p) g (i x) =
      i (if (D.bitsAt (GoodPlace p) g).2 then star x else x)) →
    ∀ (Hleft Hright : (GoodQuadField b)[X]),
    Hleft.map i.toRingHom = D.leftAt (GoodPlace p) → Hright.map i.toRingHom = D.rightAt (GoodPlace p) →
    let M := geometry p d a b good unram i hi
    ∀ (E : M.Divisor) (f : M.RationalFunction),
    M.model.deg E = 0 →
    M.model.deg (M.left D Hleft) = 0 →
    (∀ H ∈ ({Hright,-Hright} : Set (GoodQuadField b)[X]), M.model.deg (M.right D H) = 0) →
    M.model.picConjugate (M.model.pic E)-M.model.pic E = M.model.pic (M.left D Hleft) →
    M.model.div (Additive.ofMul f) = M.left D Hleft-(M.model.conjugate E-E) →
    M.model.div (Additive.ofMul (M.rightFunction D)) = M.right D Hright+M.right D (-Hright) →
    (∀ H ∈ ({Hright,-Hright} : Set (GoodQuadField b)[X]),
      Disjoint (M.model.reduction (M.model.div (Additive.ofMul f))) (M.model.reduction (M.right D H))) →
    (∀ e ∈ ({E,M.model.conjugate E} : Set M.Divisor),
      Disjoint (M.model.reduction (M.model.div (Additive.ofMul (M.rightFunction D)))) (M.model.reduction e)) →
    LocalBrauerComparison.IsMultiplicativeCocycle (GoodPlace p) (M.raw D Hright E f) ∧
      F.represents (GoodPlace p) (M.raw D Hright E f) (P.classAt (neighborAPCurve d) D (GoodPlace p))

#print axioms PairSeed.goodCurveInput
end
end Seven.Tower.Pairing
