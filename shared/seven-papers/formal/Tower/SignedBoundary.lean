import Tower.SignedLift
import Tower.IsogenyKummer

namespace Seven.Tower.Signed
open Seven.Tower.Norm Seven.Tower.Ambient Seven.Tower.RationalSites
open Seven.Tower.Pairing Seven.Tower.Pairing.NeighborPicard Seven.Tower.Primes.Data
open Seven.Descent Seven.Descent.Global Seven.Mumford
noncomputable section

namespace Eigen
variable {C : Coeff rational} (P : Eigen C)

/-- The ordinary connecting cocycle of the point on the auxiliary twist.
The auxiliary action and the target action agree on geometric two-torsion. -/
def Auxiliary (z : (raw C).cycles) : Prop :=
  ∃ T : C.M, (2:ℕ) • T = P.u ∧ ∀ g, z.val g =
    (if character P.a g then -C.act g T else C.act g T) - T

theorem compare {z : (raw C).cycles} (hz : P.Auxiliary z)
    (h₂ : ∀ g, (2:ℕ) • z.val g = 0) :
    forgetTwo C (Isogeny.cocycleClass C z h₂) = forgetTwo C P.lift := by
  change (raw C).cls z = (raw C).cls P.cycle
  obtain ⟨T,ht,r⟩ := hz
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨T,funext fun g => ?_⟩
  change C.act g T - T = z.val g - signCochain C P.u (character P.a) g
  rw [r]
  have h := twisted_kummer (character P.a g) T (C.act g T) P.u
    (by rw [← map_nsmul,ht,P.acts])
  unfold signCochain
  rw [← h,sub_sub_cancel]

end Eigen

structure Involutions : Prop where
  atGlobal : InvolutionIdentified L
  localAt : ∀ v : Place, InvolutionIdentified (Jacobian.Lᵥ v)

variable (I : Involutions)
def iso (d : ℚ) [NeZero d] : (geometric d).Hom (right d) :=
  toTwistedNeighbor d I.atGlobal I.localAt

theorem local_bijective (d : ℚ) [NeZero d] (v : Place) :
    Function.Bijective ((iso I d).fv v) :=
  scaling (d:=d) (Jacobian.incl v (root d)) (by rw [← map_pow,sq,AlgHom.commutes])

/-- A monic degree-two graph, on the auxiliary twist, with two distinct
geometric points away from ramification. The variable k controls a
rational rescaling of the ordinate. -/
def Graph {d : ℚ} [NeZero d] (P : MumfordPair) (k : ℚ) (X : Eigen (geometric d)) : Prop :=
  (∃ u v : ℚ, P.U = [v,u,1]) ∧ (∃ q, CurveIdentity P q) ∧
  -P.A * X.a * k^2 = d ∧ X.a ≠ 0 ∧
  (∀ x : L, QPoly.eval x P.U = 0 →
    QPoly.eval x f ≠ 0 ∧ QPoly.eval x (qDerivative P.U) ≠ 0) ∧
  let G := curveGraph (algebraMap ℚ L d) (qpol P.U)
    (Polynomial.C (root X.a * algebraMap ℚ L k) * qpol P.V)
  ∃ h : IsUnit (G : FracIdeal (Coordinate d L)), X.u = idealClass G h

def monic (P : MumfordPair) :=
  let D := algebraMap ℚ (K .B) (-P.A)
  let x := theta .B
  let u := algebraMap ℚ (K .B) P.U[1]!
  let v := algebraMap ℚ (K .B) P.U[0]!
  (D*x)^2 + D*u*(D*x) + D^2*v

/-- Stoll, §4, Lemma 4.1, on the auxiliary curve with its point at infinity.
The numerical labels and the signed representatives do not appear here. -/
def Evaluation {d : ℚ} [NeZero d] (e : H (right d) ≃+ Additive (Sq (K .B))) : Prop :=
  ∀ (P : MumfordPair) (k : ℚ) (X : Eigen (geometric d)), Graph P k X →
    ∃ (z : (raw (geometric d)).cycles) (h₂ : ∀ g, (2:ℕ) • z.val g = 0),
      X.Auxiliary z ∧ e (mapH (iso I d) (Isogeny.cocycleClass _ z h₂)) =
        Additive.ofMul (cl (monic P))

end
#print axioms Eigen.compare
#print axioms local_bijective
end Seven.Tower.Signed
