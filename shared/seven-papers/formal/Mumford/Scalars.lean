import Mumford.QuadraticNorm

/-! Exact rational calculations in the two octic quotient algebras.
The scalar divisions are checked by clearing denominators and exhibiting inverses. -/

namespace Seven.Mumford

open Polynomial

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

local infixl:65 " +ₚ " => QPoly.add
local infixl:65 " -ₚ " => QPoly.sub
local infixl:70 " *ₚ " => QPoly.mul

abbrev ModEq (D p q : QPoly) : Prop :=
  QPoly.trim (QPoly.remainder D (p -ₚ q)) = []

theorem ModEq.sound {R : Type*} [CommRing R] [Algebra ℚ R] {D p q : QPoly}
    (h : ModEq D p q) (m : R) (hm : QPoly.eval m D = 0) :
    QPoly.eval m p = QPoly.eval m q := by
  have hz := QPoly.verify m hm (p := p -ₚ q) (q := []) h
  exact sub_eq_zero.mp (by simpa using hz)

structure ScalarInput where
  D : QPoly
  P : MumfordPair
  n : QPoly
  wLinear : QPoly
  wConstant : QPoly
  otherLinear : ℚ
  otherConstant : ℚ
  otherV : BPoly
  a : ℚ
  b : ℚ
  z0 : ℚ
  z1 : ℚ

structure ScalarData where
  T : QPoly
  k0 : QPoly
  k1 : QPoly
  Cvalue : QPoly
  invWSq : QPoly
  invDen : QPoly
  invT : QPoly

namespace ScalarInput

def otherU (P : ScalarInput) : BPoly :=
  BPoly.lift [P.otherConstant, P.otherLinear, 1]

def h (P : ScalarInput) : BPoly := hExpression P.P P.n
def kap (P : ScalarInput) : ℚ := P.z0^2 - P.a * P.b * P.z1^2

def Tnum (P : ScalarInput) : QPoly :=
  BPoly.quadNorm P.wLinear P.wConstant P.otherU

def Uresultant (P : ScalarInput) (p : BPoly) : QPoly :=
  BPoly.quadNorm [P.otherLinear] [P.otherConstant] p

def quotientNorm (P : ScalarInput) (p : BPoly) : QPoly :=
  QPoly.remainder P.D (P.Uresultant p)

def h0 (P : ScalarInput) : QPoly := P.h.headD []
def W0sq (P : ScalarInput) : QPoly := QPoly.pow P.wConstant 2

def den (P : ScalarInput) (s : ScalarData) : QPoly :=
  [P.a] *ₚ QPoly.pow P.h0 2 *ₚ s.T

def k0num (P : ScalarInput) : QPoly :=
  [P.b] *ₚ P.quotientNorm P.otherV +ₚ [P.a] *ₚ P.quotientNorm P.h

def k1num (P : ScalarInput) : QPoly :=
  P.quotientNorm P.h +ₚ P.quotientNorm P.otherV -ₚ
    P.quotientNorm (BPoly.add P.h P.otherV)

def Cnum (P : ScalarInput) (s : ScalarData) : QPoly :=
  [2] +ₚ [2/P.kap] *ₚ ([P.z0] *ₚ s.k0 -ₚ [P.a*P.b*P.z1] *ₚ s.k1)

end ScalarInput

structure ScalarChecks (P : ScalarInput) (s : ScalarData) : Prop where
  kap_ne_zero : P.kap ≠ 0
  T_eq : ModEq P.D (s.T *ₚ P.W0sq) P.Tnum
  k0_eq : ModEq P.D (s.k0 *ₚ P.den s) P.k0num
  k1_eq : ModEq P.D (s.k1 *ₚ P.den s) P.k1num
  k_norm : ModEq P.D (QPoly.pow s.k0 2 -ₚ [P.a*P.b] *ₚ QPoly.pow s.k1 2) [P.kap]
  C_eq : ModEq P.D (s.Cvalue *ₚ s.T) (P.Cnum s)
  inv_W : ModEq P.D (P.W0sq *ₚ s.invWSq) [1]
  inv_den : ModEq P.D (P.den s *ₚ s.invDen) [1]
  inv_T : ModEq P.D (s.T *ₚ s.invT) [1]

def input19 : ScalarInput :=
  ⟨octic19, P1, n19, wLinear19, wConstant19, -105/4, 9/4,
    BPoly.scale [1/13] (BPoly.lift P2.V), -79, -247, 255/32, 3/32⟩

def input1027 : ScalarInput :=
  ⟨octic1027, P2, n1027, wLinear1027, wConstant1027, -30, -3,
    BPoly.lift P4.V, 1/13, 79/19, 32/3, 0⟩

def data19 : ScalarData := ⟨t19, kZero19, kOne19, scalarC19, invWSq19, invDen19, invT19⟩

def data1027 : ScalarData :=
  ⟨t1027, kZero1027, kOne1027, scalarC1027, invWSq1027, invDen1027, invT1027⟩

theorem scalar19_checked : ScalarChecks input19 data19 := by
  constructor <;> decide +kernel

theorem scalar1027_checked : ScalarChecks input1027 data1027 := by
  constructor <;> decide +kernel

section Evaluation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def normU (P : ScalarInput) (m : R) (g : BPoly) : R :=
  (quadratic (algebraMap ℚ R P.otherLinear) (algebraMap ℚ R P.otherConstant)).resultant
    (BPoly.specialize m g)

noncomputable def normW (P : ScalarInput) (m : R) : R :=
  (quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant)).resultant
    (BPoly.specialize m P.otherU)

private theorem eval_quotientNorm (P : ScalarInput) (m : R)
    (hm : QPoly.eval m P.D = 0) (g : BPoly) :
    QPoly.eval m (P.quotientNorm g) = normU P m g := by
  unfold ScalarInput.quotientNorm ScalarInput.Uresultant normU
  rw [QPoly.eval_remainder _ _ _ hm, BPoly.eval_quadNorm_resultant,
    QPoly.eval_singleton, QPoly.eval_singleton]

structure ScalarRelations (P : ScalarInput) (s : ScalarData) (m : R) : Prop where
  kap_ne_zero : P.kap ≠ 0
  tFormula : QPoly.eval m s.T * QPoly.eval m P.wConstant^2 = normW P m
  k0Formula : QPoly.eval m s.k0 * QPoly.eval m (P.den s) =
    algebraMap ℚ R P.b * normU P m P.otherV + algebraMap ℚ R P.a * normU P m P.h
  k1Formula : QPoly.eval m s.k1 * QPoly.eval m (P.den s) =
    normU P m P.h + normU P m P.otherV - normU P m (BPoly.add P.h P.otherV)
  traceNorm : QPoly.eval m s.k0 ^ 2 - algebraMap ℚ R (P.a*P.b) * QPoly.eval m s.k1 ^ 2 =
    algebraMap ℚ R P.kap
  cFormula : QPoly.eval m s.Cvalue * QPoly.eval m s.T =
    algebraMap ℚ R 2 + algebraMap ℚ R (2/P.kap) *
      (algebraMap ℚ R P.z0 * QPoly.eval m s.k0 -
        algebraMap ℚ R (P.a*P.b*P.z1) * QPoly.eval m s.k1)
  wUnit : IsUnit (QPoly.eval m P.wConstant^2)
  denUnit : IsUnit (QPoly.eval m (P.den s))
  tUnit : IsUnit (QPoly.eval m s.T)

omit [Algebra ℚ R] in
private theorem unit_of_cert_inverse (x y : R) (h : x*y = 1) : IsUnit x :=
  ⟨⟨x,y,h,mul_comm x y ▸ h⟩,rfl⟩

theorem ScalarChecks.sound {P : ScalarInput} {s : ScalarData} (h : ScalarChecks P s)
    (m : R) (hm : QPoly.eval m P.D = 0) : ScalarRelations P s m := by
  refine ⟨h.kap_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ScalarInput.W0sq, ScalarInput.Tnum, normW, BPoly.eval_quadNorm_resultant]
      using h.T_eq.sound m hm
  · simpa only [ScalarInput.k0num, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_singleton,
      eval_quotientNorm P m hm] using h.k0_eq.sound m hm
  · simpa only [ScalarInput.k1num, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_mul,
      eval_quotientNorm P m hm] using h.k1_eq.sound m hm
  · simpa only [QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_singleton]
      using h.k_norm.sound m hm
  · simpa [ScalarInput.Cnum] using h.C_eq.sound m hm
  · apply unit_of_cert_inverse _ (QPoly.eval m s.invWSq)
    simpa [ScalarInput.W0sq] using h.inv_W.sound m hm
  · apply unit_of_cert_inverse _ (QPoly.eval m s.invDen)
    simpa only [QPoly.eval_mul, QPoly.eval_singleton, map_one] using h.inv_den.sound m hm
  · apply unit_of_cert_inverse _ (QPoly.eval m s.invT)
    simpa only [QPoly.eval_mul, QPoly.eval_singleton, map_one] using h.inv_T.sound m hm

theorem scalarC19_formula :
    ScalarRelations input19 data19 (AdjoinRoot.root (polynomial octic19)) :=
  scalar19_checked.sound _ (root_eval octic19)

theorem scalarC1027_formula :
    ScalarRelations input1027 data1027 (AdjoinRoot.root (polynomial octic1027)) :=
  scalar1027_checked.sound _ (root_eval octic1027)

def normL : QPoly :=
  BPoly.quadNorm [-22] [-11] (BPoly.add (hExpression P1 n19) (BPoly.lift P3.V))

theorem scalarL_checked : ModEq octic19 normL scalarL := by decide +kernel

theorem scalarL_formula :
    let m := AdjoinRoot.root (polynomial octic19)
    QPoly.eval m scalarL =
      (quadratic (QPoly.eval m [-22]) (QPoly.eval m [-11])).resultant
        (BPoly.specialize m (BPoly.add (hExpression P1 n19) (BPoly.lift P3.V))) := by
  dsimp only
  rw [← scalarL_checked.sound _ (root_eval octic19)]
  exact BPoly.eval_quadNorm_resultant (AdjoinRoot.root (polynomial octic19)) [-22] [-11]
    (BPoly.add (hExpression P1 n19) (BPoly.lift P3.V))

end Evaluation
end Seven.Mumford
