import Mumford.Certificate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

open Polynomial

namespace Seven.Mumford

set_option maxRecDepth 4096

noncomputable def polynomial (p : QPoly) : ℚ[X] := QPoly.eval X p

theorem aeval_polynomial {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) (p : QPoly) :
    Polynomial.aeval t (polynomial p) = QPoly.eval t p := by
  induction p with
  | nil => simp [polynomial]
  | cons a p ih =>
    simp only [polynomial, QPoly.eval, map_add, map_mul, AlgHom.commutes, aeval_X] at *
    rw [ih]

theorem root_eval (F : QPoly) :
    QPoly.eval (AdjoinRoot.root (polynomial F)) F = 0 := by
  rw [← aeval_polynomial, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

def H0 : QPoly := [-71, -316, -306, -76, 1]
def H1 : QPoly := [297, -3852, 798, -60, 1]
def f : QPoly := 0 :: H1

/-- The four rows (A, U, V) are exactly the inputs of pairings.py's curve remainder check. -/
structure MumfordPair where
  A : ℚ
  U : QPoly
  V : QPoly

def P1 : MumfordPair := ⟨19, [9/25, -114/25, 1], [2052/125, -20292/125]⟩
def P2 : MumfordPair := ⟨1027, [9/4, -105/4, 1], [2133/8, -20145/8]⟩
def P3 : MumfordPair := ⟨19, [-11, -22, 1], [0, 304]⟩
def P4 : MumfordPair := ⟨19, [-3, -30, 1], [72, 360]⟩

def K1 : QPoly := [467856/625, 6469899/625, -26334/25, 19]
def K2 : QPoly := [505521/16, -1481961/16, -138645/4, 1027]
def K3 : QPoly := [0, -513, -722, 19]
def K4 : QPoly := [-1728, -1881, -570, 19]

def curveNumerator (P : MumfordPair) : QPoly :=
  QPoly.add (QPoly.pow P.V 2) (QPoly.scale P.A f)

def CurveIdentity (P : MumfordPair) (K : QPoly) : Prop :=
  polynomial P.V ^ 2 + C P.A * polynomial f = polynomial P.U * polynomial K

private theorem curve_of_coeffs (P : MumfordPair) (K : QPoly)
    (h : QPoly.trim (curveNumerator P) = QPoly.trim (QPoly.mul P.U K)) :
    CurveIdentity P K := by
  have h' := QPoly.eval_eq_of_trim_eq (X : ℚ[X]) h
  simpa [curveNumerator, CurveIdentity, polynomial, Polynomial.algebraMap_eq] using h'

theorem mumford1_identity : CurveIdentity P1 K1 := curve_of_coeffs _ _ (by decide +kernel)
theorem mumford2_identity : CurveIdentity P2 K2 := curve_of_coeffs _ _ (by decide +kernel)
theorem mumford3_identity : CurveIdentity P3 K3 := curve_of_coeffs _ _ (by decide +kernel)
theorem mumford4_identity : CurveIdentity P4 K4 := curve_of_coeffs _ _ (by decide +kernel)

private theorem monic_quadratic (a b : ℚ) : (polynomial [b,a,1]).Monic := by
  have h : polynomial [b,a,1] = X^2 + (C a * X + C b) := by
    simp [polynomial, QPoly.eval, Polynomial.algebraMap_eq]
    ring
  rw [h]
  apply monic_X_pow_add
  compute_degree; norm_num

private theorem curve_remainder (P : MumfordPair) (K : QPoly)
    (h : CurveIdentity P K) (hU : (polynomial P.U).Monic) :
    (polynomial P.V ^ 2 + C P.A * polynomial f) %ₘ polynomial P.U = 0 := by
  rw [h, modByMonic_eq_zero_iff_dvd hU]
  exact dvd_mul_right _ _

theorem mumford1_remainder : (polynomial P1.V ^ 2 + C P1.A * polynomial f) %ₘ polynomial P1.U = 0 :=
  curve_remainder P1 K1 mumford1_identity (monic_quadratic _ _)

theorem mumford2_remainder : (polynomial P2.V ^ 2 + C P2.A * polynomial f) %ₘ polynomial P2.U = 0 :=
  curve_remainder P2 K2 mumford2_identity (monic_quadratic _ _)

theorem mumford3_remainder : (polynomial P3.V ^ 2 + C P3.A * polynomial f) %ₘ polynomial P3.U = 0 :=
  curve_remainder P3 K3 mumford3_identity (monic_quadratic _ _)

theorem mumford4_remainder : (polynomial P4.V ^ 2 + C P4.A * polynomial f) %ₘ polynomial P4.U = 0 :=
  curve_remainder P4 K4 mumford4_identity (monic_quadratic _ _)

/-! The defining polynomials of E and F, and both directions of the root substitutions. -/

def E : QPoly := [1, 4, -3, -2, 1]
def F : QPoly := [-3, -6, 7, -2, 1]

def thetaE : QPoly := [73, -40, -36, 16]
def thetaF : QPoly := [9, 24, -4, 4]

def inverseE : QPoly := [425/128, 985/128, 387/128, -5/128]
def inverseF : QPoly := [-25/64, 113/192, -17/192, 1/576]

private theorem root_substitution {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : R) (p q F' : QPoly) (hz : QPoly.eval z F' = 0)
    (h : QPoly.trim (QPoly.remainder F' (QPoly.comp p q)) = []) :
    QPoly.eval (QPoly.eval z q) p = 0 := by
  simpa [QPoly.eval_comp] using QPoly.verify z hz (q := []) h

theorem E_root_transform :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial E)) thetaE) H0 = 0 :=
  root_substitution _ H0 thetaE E (root_eval E) (by decide +kernel)

theorem F_root_transform :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial F)) thetaF) H1 = 0 :=
  root_substitution _ H1 thetaF F (root_eval F) (by decide +kernel)

theorem E_inverse_root_transform :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial H0)) inverseE) E = 0 :=
  root_substitution _ E inverseE H0 (root_eval H0) (by decide +kernel)

theorem F_inverse_root_transform :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial H1)) inverseF) F = 0 :=
  root_substitution _ F inverseF H1 (root_eval H1) (by decide +kernel)

private theorem inverse_substitution {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : R) (p q F' : QPoly) (hz : QPoly.eval z F' = 0)
    (h : QPoly.trim (QPoly.remainder F' (QPoly.comp p q)) = [0, 1]) :
    QPoly.eval (QPoly.eval z q) p = z := by
  simpa [QPoly.eval_comp, QPoly.eval] using QPoly.verify z hz (q := [0, 1]) h

theorem E_transform_roundtrip :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial E)) thetaE) inverseE =
      AdjoinRoot.root (polynomial E) :=
  inverse_substitution _ inverseE thetaE E (root_eval E) (by decide +kernel)

theorem H0_transform_roundtrip :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial H0)) inverseE) thetaE =
      AdjoinRoot.root (polynomial H0) :=
  inverse_substitution _ thetaE inverseE H0 (root_eval H0) (by decide +kernel)

theorem F_transform_roundtrip :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial F)) thetaF) inverseF =
      AdjoinRoot.root (polynomial F) :=
  inverse_substitution _ inverseF thetaF F (root_eval F) (by decide +kernel)

theorem H1_transform_roundtrip :
    QPoly.eval (QPoly.eval (AdjoinRoot.root (polynomial H1)) inverseF) thetaF =
      AdjoinRoot.root (polynomial H1) :=
  inverse_substitution _ thetaF inverseF H1 (root_eval H1) (by decide +kernel)

end Seven.Mumford


