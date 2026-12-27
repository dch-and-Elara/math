import Tower.SignedGlobal
import Tower.PairingSignedGraphMatches

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites NeighborPicard Ambient Signed Primes.Data Seven.Tower.Norm
noncomputable section

/-- The two affine charts of the odd quintic model give its smooth proper
    model with the rational points above zero and infinity. This record
    supplies the polynomial hypotheses, before any pairing is chosen. -/
structure OddAPCurve where
  f : (K : Type) → [Field K] → [Algebra ℚ K] → K[X]
  map_f : ∀ {K E : Type} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (i : K →ₐ[ℚ] E), (f K).map i.toRingHom = f E
  degree : ∀ (K : Type) [Field K] [Algebra ℚ K], (f K).natDegree = 5
  separable : ∀ (K : Type) [Field K] [Algebra ℚ K], (f K).Separable
  branch : ∀ (K : Type) [Field K] [Algebra ℚ K], (f K).eval 0 = 0
  domain : ∀ (K : Type) [Field K] [Algebra ℚ K], IsDomain (QuadraticAlgebra K[X] (f K) 0)

namespace OddAPCurve
variable (C : OddAPCurve)

abbrev Affine (K : Type) [Field K] [Algebra ℚ K] := QuadraticAlgebra K[X] (C.f K) 0

instance affineDomain (K : Type) [Field K] [Algebra ℚ K] : IsDomain (C.Affine K) := C.domain K

def x {K : Type} [Field K] [Algebra ℚ K] : K[X] →+* C.Affine K := algebraMap _ _
def y {K : Type} [Field K] [Algebra ℚ K] : C.Affine K := QuadraticAlgebra.omega

def graph {K : Type} [Field K] [Algebra ℚ K] (U H : K[X]) : Ideal (C.Affine K) :=
  graphIdeal (C.x U) (C.y-C.x H)

def changeField {K E : Type} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (i : K →ₐ[ℚ] E) : C.Affine K →+* C.Affine E where
  toFun z := ⟨z.re.map i.toRingHom,z.im.map i.toRingHom⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_one i.toRingHom
    · exact Polynomial.map_zero i.toRingHom
  map_add' := by intros; ext <;> simp
  map_mul' := by
    intro z w
    apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.re_mul]
      exact Or.inl (Or.inl (by simpa using C.map_f i))
    · simp [QuadraticAlgebra.im_mul]

theorem changeField_injective {K E : Type} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (i : K →ₐ[ℚ] E) : Function.Injective (C.changeField i) := by
  intro z w h
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective i.toRingHom i.injective (congrArg QuadraticAlgebra.re h)
  · exact Polynomial.map_injective i.toRingHom i.injective (congrArg QuadraticAlgebra.im h)

def coeff : Coeff rational where
  M := Additive (ClassGroup (C.Affine L))
  ab := inferInstance
  act g := (ClassGroup.map (C.changeField (g : Absolute).toAlgHom) (C.changeField_injective _)).toAdditive
  L v := Additive (ClassGroup (C.Affine (LocalClosure v)))
  abv _ := inferInstance
  embed v := (ClassGroup.map (C.changeField (Jacobian.incl v)) (C.changeField_injective _)).toAdditive
  localAct v g := (ClassGroup.map (C.changeField ((Jacobian.gal v g).restrictScalars ℚ).toAlgHom)
    (C.changeField_injective _)).toAdditive

end OddAPCurve

/-- Global graph lifts based at infinity and at the zero branch, with a
    chosen global two-cochain. The two characters can be different. -/
structure APGraphPair where
  u : ℚ × ℚ
  q : ℚ × ℚ
  jLeft : L[X]
  jRight : L[X]
  χ : Absolute → Bits
  ε : Absolute → Absolute → L

namespace APGraphPair
variable (D : APGraphPair)

def U (K : Type) [Field K] [Algebra ℚ K] : K[X] :=
  quadratic (algebraMap ℚ K D.u.1) (algebraMap ℚ K D.u.2)
def Q (K : Type) [Field K] [Algebra ℚ K] : K[X] :=
  quadratic (algebraMap ℚ K D.q.1) (algebraMap ℚ K D.q.2)
def leftIdeal (C : OddAPCurve) : Ideal (C.Affine L) := C.graph (D.U L) D.jLeft
def rightIdeal (C : OddAPCurve) : Ideal (C.Affine L) := C.graph (D.Q L) D.jRight
def κ : L := graphEvalInfinity (D.Q L) (D.U L)

structure Global (C : OddAPCurve) : Prop where
  zero_support : (D.U L).eval 0 ≠ 0 ∧ (D.Q L).eval 0 ≠ 0
  cross_support : IsCoprime (D.U L) (D.Q L)
  unramified_support : IsCoprime (D.U L) (C.f L) ∧ IsCoprime (D.Q L) (C.f L)
  on_curve : D.U L ∣ C.f L-D.jLeft^2 ∧ D.Q L ∣ C.f L-D.jRight^2
  character_lc : IsLocallyConstant D.χ
  character_mul : ∀ g h, D.χ (g*h) = xor (D.χ g) (D.χ h)
  ordinate_action : ∀ g : Absolute,
    D.jLeft.map g.toAlgHom.toRingHom = (if (D.χ g).1 then -D.jLeft else D.jLeft) ∧
    D.jRight.map g.toAlgHom.toRingHom = (if (D.χ g).2 then -D.jRight else D.jRight)
  left_principal : D.leftIdeal C * C.graph (D.U L) (-D.jLeft) = Ideal.span {C.x (D.U L)}
  right_principal : D.rightIdeal C * C.graph (D.Q L) (-D.jRight) * Ideal.span {C.x (X^2 : L[X])} =
    Ideal.span {C.x (D.Q L)} * C.graph (X : L[X]) 0 ^ 4
  branch_principal : C.graph (X : L[X]) 0 ^ 2 = Ideal.span {C.x (X : L[X])}
  reciprocity : (D.Q L).resultant (D.U L) / ((D.U L).eval 0)^2 = D.κ
  correction_lc : IsLocallyConstant (Function.uncurry D.ε)
  correction_ne : ∀ g h, D.ε g h ≠ 0
  correction_boundary : ∀ g h k : Absolute,
    g (D.ε h k) / D.ε (g*h) k * D.ε g (h*k) / D.ε g h =
      D.κ ^ (bit (D.χ g).1 * bit (D.χ h).1 * bit (D.χ k).2) /
        D.κ ^ (bit (D.χ g).1 * bit (D.χ h).2 * bit (D.χ k).2)

/-- The two Sha conditions concern the classes of the global lifts.
    They are separate from the geometric and cochain identities of `Global`. -/
def Sha (C : OddAPCurve) : Prop :=
  ∃ (hu : IsUnit (D.leftIdeal C : FracIdeal (C.Affine L)))
    (hq : IsUnit (D.rightIdeal C : FracIdeal (C.Affine L))),
    (fun g => if (D.χ g).1 then idealClass (D.leftIdeal C) hu else 0) ∈ C.coeff.cycles ∧
    (fun g => if (D.χ g).2 then idealClass (D.rightIdeal C) hq else 0) ∈ C.coeff.cycles

def bitsAt (v : Place) (g : LocalGalois v) := D.χ (rational.res v g)

def leftAt (v : Place) : (LocalClosure v)[X] := D.jLeft.map (Jacobian.incl v).toRingHom
def rightAt (v : Place) : (LocalClosure v)[X] := D.jRight.map (Jacobian.incl v).toRingHom

end APGraphPair

/-- Local data for a degree-two graph lift of the trivialization. Its
    Galois image can have a different abscissa. Neither the equality of the
    characters nor any particular coefficients are part of this interface. -/
structure APLocalGraph (C : OddAPCurve) (D : APGraphPair) (v : Place) where
  W : (LocalClosure v)[X]
  H : (LocalClosure v)[X]
  denom : (LocalClosure v)[X]
  monic : W.Monic ∧ denom.Monic
  degree : W.natDegree = 2 ∧ denom.natDegree = 2
  points : W ∣ C.f (LocalClosure v)-H^2
  affine_support : IsCoprime W (C.f (LocalClosure v))
  first_domain : IsCoprime (D.Q (LocalClosure v)) denom ∧ denom.eval 0 ≠ 0 ∧ H.eval 0 ≠ 0 ∧
    ∀ b : Bool, IsCoprime (D.Q (LocalClosure v)) ((if b then -D.rightAt v else D.rightAt v)-H)
  second_domain : IsCoprime W (D.Q (LocalClosure v)) ∧ W.eval 0 ≠ 0
  first_principal : ∀ g : LocalGalois v,
    let i := (Jacobian.gal v g).toRingEquiv.toRingHom
    let E := C.graph W H
    let Eg := C.graph (W.map i) (H.map i)
    if (D.bitsAt v g).1 then
      C.graph (D.U (LocalClosure v)) (D.leftAt v) * E * Ideal.span {C.x denom} =
        Ideal.span {C.y-C.x H} * Eg
    else E = Eg
  second_principal :
    let Q := D.Q (LocalClosure v)
    let J := D.rightAt v
    C.graph Q J * C.graph Q (-J) * Ideal.span {C.x (X^2 : (LocalClosure v)[X])} =
      Ideal.span {C.x Q} * C.graph (X : (LocalClosure v)[X]) 0 ^ 4
  trivializes : ∃ (u : IsUnit (C.graph W H : FracIdeal (C.Affine (LocalClosure v))))
    (p : IsUnit (D.leftIdeal C : FracIdeal (C.Affine L))), ∀ g,
      C.coeff.embed v (if (D.bitsAt v g).1 then idealClass (D.leftIdeal C) p else 0) =
        @Sub.sub (C.coeff.L v) _ (C.coeff.localAct v g (idealClass (C.graph W H) u)) (idealClass (C.graph W H) u)

namespace APLocalGraph
variable {C : OddAPCurve} {D : APGraphPair} {v : Place} (E : APLocalGraph C D v)

/-- The quotient of the two actual function evaluations and the localized
    global correction. This is the coordinate expression for the AP rule. -/
def raw : LocalTwoCochain v := fun g h =>
  (if (D.bitsAt v g).1 && (D.bitsAt v h).2 then
    graphEvalZero (D.Q (LocalClosure v))
      (if (D.bitsAt v g).2 then -D.rightAt v else D.rightAt v) E.H E.denom else 1) /
    ((if (D.bitsAt v g).2 && (D.bitsAt v h).2 then graphEvalInfinity (D.Q (LocalClosure v)) E.W else 1) *
      Jacobian.incl v (D.ε (rational.res v g) (rational.res v h)))
end APLocalGraph

/-- Poonen–Stoll §3.2, specialized to arbitrary smooth odd quintic models
    and quadratic graph lifts. The projective degree-zero divisors use
    the finite Cartier ideals, with the missing orders supplied by the
    rational infinity. `classAt` fixes the global lifts and correction
    before the local trivializer is chosen. -/
structure AlgebraicCurveAP {B : RelativeBrauer} (F : LocalBrauerComparison B) where
  classAt : OddAPCurve → APGraphPair → ∀ v, B.Br v
  formula : ∀ (C : OddAPCurve) (D : APGraphPair), D.Global C → D.Sha C → ∀ v (E : APLocalGraph C D v),
    F.represents v E.raw (classAt C D v)

end
end Seven.Tower.Pairing
