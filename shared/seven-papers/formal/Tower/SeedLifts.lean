import Tower.Hensel
import Tower.Further

namespace Seven.Tower.Seed
open Polynomial
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def octicPoly : ℤ[X] := 149361408*X^8 + 11711831040*X^7 - 295798809600*X^6 +
  2920565088000*X^5 + 2359532100000*X^4 - 16515100200000*X^3 -
  9458561000000*X^2 - 2117716250000*X + 152719921875

@[simp] lemma octic_eval (a : ℤ) : octicPoly.eval a = octic a := by
  simp [octicPoly,octic]

def numCPoly : ℤ[X] :=
  (-107014797961808339002522708330115336429097463630758924575616)*X^7 +
  (-8358611952344264192037379768114386471263666778834361247757120)*X^6 +
  (214493300256472820373144716102404190465913054105766890575546400)*X^5 +
  (-2157782708891591258109678131876767441200620788375707560133810000)*X^4 +
  (-1039962411814133071320554485958550806000807344994303626603725000)*X^3 +
  (12249522661625523561389314060078798823313284370862530765576712500)*X^2 +
  (2916303854100843019632817978590155735721929513655381897612218750)*X^1 +
  (-205593836625778861257790681805353386439521333325873090158046875)*X^0

@[simp] lemma numC_eval (a : ℤ) : numCPoly.eval a = numC a := by
  simp [numCPoly,numC]

def numLPoly : ℤ[X] :=
  (-8180617517678592)*X^7 +
  (-641647614461091840)*X^6 +
  (16187391348832972800)*X^5 +
  (-159541697880472320000)*X^4 +
  (-133929807776995200000)*X^3 +
  (907638430906996800000)*X^2 +
  (568909785608116000000)*X^1 +
  (151670328681430000000)*X^0

@[simp] lemma numL_eval (a : ℤ) : numLPoly.eval a = numL a := by
  simp [numLPoly,numL]

@[simp] lemma slope_eval (a : ℤ) : octicPoly.derivative.eval a = slope a := by
  simp [octicPoly,slope,derivative_mul,derivative_pow]
  ring

theorem lift_octic {p : ℕ} [Fact p.Prime] (x : ℤ)
    (hx : octic x % p = 0) (hd : slope x % p ≠ 0) :
    ∃ z : ℤ_[p], aeval z octicPoly = 0 ∧ PadicInt.toZMod z = (x : ZMod p) :=
  lift_root _ _ (by rwa [octic_eval]) (by rwa [slope_eval])

local instance : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
local instance : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩

theorem same_lift :
    ∃ z : ℤ_[85121], aeval z octicPoly = 0 ∧ PadicInt.toZMod z = 48048 ∧
    ResidueNonSquare (aeval z numCPoly) denC ∧ ResidueNonSquare (aeval z numLPoly) denL := by
  obtain ⟨_,_,hx,hd,hc,hl⟩ := seed85121
  obtain ⟨z,hz,h⟩ := lift_octic (p:=85121) 48048 hx (by norm_num [hd])
  refine ⟨z,hz,by simpa using h,?_,?_⟩
  · exact nonsquare_lift numCPoly (v:=32170) h hc.1 (by rw [numC_eval]; exact hc.2)
      (by simpa using nonsquare_85121_32170)
  · exact nonsquare_lift numLPoly (v:=68256) h hl.1 (by rw [numL_eval]; exact hl.2)
      (by simpa using nonsquare_85121_68256)

theorem two_lifts :
    ∃ z w : ℤ_[3617], z ≠ w ∧ aeval z octicPoly = 0 ∧ aeval w octicPoly = 0 ∧
    ResidueNonSquare (aeval z numCPoly) denC ∧ ResidueNonSquare (aeval w numCPoly) denC := by
  obtain ⟨_,_,hx,hd,hc,hy,he,hf⟩ := seed3617
  obtain ⟨z,hz,h⟩ := lift_octic (p:=3617) 1100 hx (by norm_num [hd])
  obtain ⟨w,hw,hh⟩ := lift_octic (p:=3617) 2289 hy (by norm_num [he])
  refine ⟨z,w,?_,hz,hw,?_,?_⟩
  · intro e
    have h1 : (1100 : ZMod 3617) ≠ 2289 := by decide
    apply h1
    simpa using h.symm.trans ((congrArg PadicInt.toZMod e).trans hh)
  · exact nonsquare_lift numCPoly (v:=1497) h hc.1 (by rw [numC_eval]; exact hc.2)
      (by simpa using nonsquare_3617_1497)
  · exact nonsquare_lift numCPoly (v:=1474) hh hf.1 (by rw [numC_eval]; exact hf.2)
      (by simpa using nonsquare_3617_1474)

end
#print axioms same_lift
#print axioms two_lifts
end Seven.Tower.Seed
