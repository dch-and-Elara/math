import Tower.SeedLifts
import Mathlib.Tactic.Linarith

namespace Seven.Tower.Seed
open Polynomial PadicInt
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma field_nonsquare {y : ℤ_[p]} {d : ℤ} (h : ResidueNonSquare y d) :
    ¬ IsSquare ((y : ℚ_[p]) / (d : ℚ_[p])) := by
  rintro ⟨x,hx⟩
  have hd : ‖(d : ℚ_[p])‖ = 1 := by rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]; exact h.1
  have ht : ‖x‖ ≤ 1 := by
    have he := congrArg norm hx
    rw [norm_div,hd,div_one,norm_mul,← PadicInt.norm_def] at he
    nlinarith [PadicInt.norm_le_one y]
  let u : ℤ_[p] := ⟨x,ht⟩
  apply h.2 u
  rw [pow_two]
  apply Subtype.ext
  change (↑((d:ℤ_[p]) * (u*u)) : ℚ_[p]) = (y : ℚ_[p])
  simp only [PadicInt.coe_mul, PadicInt.coe_intCast]
  rw [mul_comm]
  exact ((div_eq_iff (norm_pos_iff.mp (by rw [hd]; exact zero_lt_one))).mp hx).symm

lemma lift_modulus (f : ℤ[X]) (n : ℕ) {a : ℤ} (z : ℤ_[p])
    (hz : aeval z f = 0) (ha : PadicInt.toZMod z = (a : ZMod p))
    (h : (p:ℤ)^n ∣ f.eval a) (hd : f.derivative.eval a % p ≠ 0) :
    PadicInt.toZModPow n z = (a : ZMod (p^n)) := by
  let δ := z - (a:ℤ_[p])
  obtain ⟨q,hq⟩ := (f.map (algebraMap ℤ ℤ_[p])).binom_expansion (a : ℤ_[p]) δ
  simp only [eval_map_algebraMap,derivative_map,aeval_int] at hq
  have he : (a:ℤ_[p])+δ = z := add_sub_cancel _ _
  rw [he,hz] at hq
  have hu : IsUnit ((↑(f.derivative.eval a) : ℤ_[p])+q*δ) := by
    apply PadicInt.isUnit_iff.mpr
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,← toZMod_eq_zero]
    have ed : PadicInt.toZMod δ = 0 := by simp [δ,ha]
    rwa [map_add,map_mul,ed,mul_zero,add_zero,map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  have eq : ((↑(f.derivative.eval a) : ℤ_[p])+q*δ)*δ = -(↑(f.eval a) : ℤ_[p]) := by
    linear_combination -hq
  rw [← map_intCast (PadicInt.toZModPow n) a,← sub_eq_zero,← map_sub,← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton,← hu.dvd_mul_left,eq,dvd_neg]
  simpa using (map_dvd (algebraMap ℤ ℤ_[p]) h)

lemma reduce_pow (f : ℤ[X]) (n : ℕ) {z : ℤ_[p]} {a : ℤ}
    (ha : PadicInt.toZModPow n z = (a:ZMod (p^n))) :
    PadicInt.toZModPow n (aeval z f) = (↑(f.eval a) : ZMod (p^n)) := by
  let g : ℤ_[p] →ₐ[ℤ] ZMod (p^n) := (PadicInt.toZModPow n).toIntAlgHom
  change g (aeval z f) = _
  have he : g z = (a : ZMod (p^n)) := ha
  rw [← aeval_algHom_apply,he,aeval_int]

local instance : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem at79 :
    ∃ z : ℤ_[79], aeval z octicPoly = 0 ∧
      PadicInt.toZModPow 2 z = 1626 ∧
      PadicInt.toZModPow 2 (aeval z numCPoly) = 75*79 ∧
      IsUnit (denC : ℤ_[79]) := by
  obtain ⟨z,hz,ha⟩ := lift_octic (p:=79) 1626 (by decide) (by decide)
  have he := lift_modulus octicPoly 2 z hz ha (by rw [octic_eval,Int.dvd_iff_emod_eq_zero]; decide)
    (by rw [slope_eval]; decide)
  refine ⟨z,hz,by simpa using he,?_,?_⟩
  · rw [reduce_pow _ _ he,numC_eval]; decide
  · apply PadicInt.isUnit_iff.mpr
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,PadicInt.norm_int_lt_one_iff_dvd,Int.dvd_iff_emod_eq_zero]
    decide

theorem at3 :
    ∃ z : ℤ_[3], aeval z octicPoly = 0 ∧
      PadicInt.toZMod (aeval z numLPoly) = 1 ∧
      PadicInt.toZModPow 3 (denL : ℤ_[3]) = 9 := by
  obtain ⟨z,hz,h⟩ := lift_octic (p:=3) 0 (by decide) (by decide)
  refine ⟨z,hz,?_,?_⟩
  · rw [reduction _ h,numL_eval]; decide
  · rw [map_intCast]; decide

end
#print axioms field_nonsquare
#print axioms at79
#print axioms at3
end Seven.Tower.Seed
