import Tower.LocalLifts
import Mumford.SeedBridge

namespace Seven.Tower.Seed
open Polynomial Seven.Mumford
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def d1027 : ℤ := 7157171197454971452957444040467339542528
def f1027 : ℤ[X] :=
  (2644083)*X^8 +
  (72795024)*X^7 +
  (788254416)*X^6 +
  (5575559616)*X^5 +
  (-21068617440)*X^4 +
  (-195764093184)*X^3 +
  (971752258816)*X^2 +
  (-3150905752576)*X^1 +
  (4018401956608)*X^0
lemma f1027_eq (a : ℤ) :
    (↑(f1027.eval a) : ℚ) = QPoly.eval (a:ℚ) octic1027 := by
  norm_num [f1027,octic1027,QPoly.eval]
  ring

lemma f1027_eval (a : ℤ) :
    f1027.eval a = (2644083)*a^8 +
      (72795024)*a^7 +
      (788254416)*a^6 +
      (5575559616)*a^5 +
      (-21068617440)*a^4 +
      (-195764093184)*a^3 +
      (971752258816)*a^2 +
      (-3150905752576)*a^1 +
      (4018401956608)*a^0 := by simp [f1027]

def n1027 : ℤ[X] :=
  (27206424965159570028876682403742615)*X^7 +
  (866478255957185922960231155082587910)*X^6 +
  (11835487402856493287438070438007598316)*X^5 +
  (107982991240339606025349966807894005304)*X^4 +
  (242840426335548806531773487346696411984)*X^3 +
  (-1028205297270202926470517686956904695008)*X^2 +
  (5452610183747483319516599223922756316736)*X^1 +
  (-8829582116916406591419922006905525055872)*X^0
lemma n1027_eq (a : ℤ) :
    (↑(n1027.eval a) : ℚ) = d1027 * QPoly.eval (a:ℚ) scalarC1027 := by
  norm_num [n1027,scalarC1027,QPoly.eval,d1027]
  ring

lemma n1027_eval (a : ℤ) :
    n1027.eval a = (27206424965159570028876682403742615)*a^7 +
      (866478255957185922960231155082587910)*a^6 +
      (11835487402856493287438070438007598316)*a^5 +
      (107982991240339606025349966807894005304)*a^4 +
      (242840426335548806531773487346696411984)*a^3 +
      (-1028205297270202926470517686956904695008)*a^2 +
      (5452610183747483319516599223922756316736)*a^1 +
      (-8829582116916406591419922006905525055872)*a^0 := by simp [n1027]

lemma f1027_deriv (a : ℤ) :
    f1027.derivative.eval a =
      8*2644083*a^7 + 7*72795024*a^6 + 6*788254416*a^5 + 5*5575559616*a^4 -
      4*21068617440*a^3 - 3*195764093184*a^2 + 2*971752258816*a - 3150905752576 := by
  simp [f1027,derivative_mul,derivative_pow]
  ring

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem at13 :
    ∃ z : ℤ_[13], aeval z f1027 = 0 ∧ PadicInt.toZModPow 2 z = 136 ∧
      PadicInt.toZModPow 2 (aeval z n1027) = 13 * 12 * d1027 ∧
      IsUnit (d1027 : ℤ_[13]) := by
  have hd : f1027.derivative.eval 136 % 13 ≠ 0 := by rw [f1027_deriv]; decide
  obtain ⟨z,hz,ha⟩ := lift_root (p:=13) f1027 136 (by rw [f1027_eval]; decide) hd
  have he := lift_modulus f1027 2 z hz ha
    (by rw [f1027_eval,Int.dvd_iff_emod_eq_zero]; decide) hd
  refine ⟨z,hz,by simpa using he,?_,?_⟩
  · rw [reduce_pow _ _ he,n1027_eval]; decide
  · apply PadicInt.isUnit_iff.mpr
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,PadicInt.norm_int_lt_one_iff_dvd,Int.dvd_iff_emod_eq_zero]
    decide

theorem at19 :
    ∃ z : ℤ_[19], aeval z f1027 = 0 ∧ PadicInt.toZModPow 2 z = 207 ∧
      PadicInt.toZModPow 2 (aeval z n1027) = 19 * 18 * d1027 ∧
      IsUnit (d1027 : ℤ_[19]) := by
  have hd : f1027.derivative.eval 207 % 19 ≠ 0 := by rw [f1027_deriv]; decide
  obtain ⟨z,hz,ha⟩ := lift_root (p:=19) f1027 207 (by rw [f1027_eval]; decide) hd
  have he := lift_modulus f1027 2 z hz ha
    (by rw [f1027_eval,Int.dvd_iff_emod_eq_zero]; decide) hd
  refine ⟨z,hz,by simpa using he,?_,?_⟩
  · rw [reduce_pow _ _ he,n1027_eval]; decide
  · apply PadicInt.isUnit_iff.mpr
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,PadicInt.norm_int_lt_one_iff_dvd,Int.dvd_iff_emod_eq_zero]
    decide

/-- Odd-prime formula: valuations (0,1) at 13 and (-1,1) at 19.
The unit parts of the second scalar are supplied by the two lifted roots. -/
theorem odd_symbols :
    ((79/19 : ZMod 13)^6 = -1) ∧
    ((-1 : ZMod 19)^9 * (79 : ZMod 19)^9 * ((18 : ZMod 19)^9)⁻¹ = -1) := by
  decide +kernel

end
#print axioms at13
#print axioms at19
#print axioms odd_symbols
end Seven.Tower.Seed
