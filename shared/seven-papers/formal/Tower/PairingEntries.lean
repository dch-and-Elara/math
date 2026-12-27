import Tower.PairingNorms
import Tower.PairingDivisors

namespace Seven.Tower.Pairing
open Polynomial Seed Seven.Mumford
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : ℕ} [Fact p.Prime]

private theorem value_digit (f : ℤ[X]) {a r d : ℤ} {z : ℤ_[p]}
    (ha : PadicInt.toZMod z = (a : ZMod p))
    (h : Value p a r f.eval d) (hr : (r : ZMod p) ≠ 0) :
    Digit ((↑(aeval z f) : ℚ_[p]) / (d : ℚ_[p])) 0 (r : ZMod p) := by
  have hd : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    exact h.1
  have he : (↑(f.eval a) : ZMod p) = (r : ZMod p)*d := by
    rw [← sub_eq_zero, ← Int.cast_mul, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.dvd_iff_emod_eq_zero]
    exact h.2
  have hnum := residue_digit _ ((reduction f ha).trans he) (mul_ne_zero hr hd)
  have hden := residue_digit (d : ℤ_[p]) (map_intCast _ _) hd
  simpa only [sub_zero, mul_div_cancel_right₀ _ hd, PadicInt.coe_intCast] using hnum.div hden

private theorem nonsquare_test {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (h : ∀ x, x^2 ≠ d) : ¬IsSquare d := by
  rintro ⟨x,hx⟩
  exact h x ((pow_two _).trans hx.symm)

local instance pairingEntriesPrime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance pairingEntriesPrime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance pairingEntriesPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance pairingEntriesPrime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance pairingEntriesPrime71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance pairingEntriesPrime79 : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance pairingEntriesPrime85121 : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
local instance pairingEntriesPrime3617 : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩

theorem negative_at3_norm :
    ∃ z : ℤ_[3], aeval z octicPoly = 0 ∧
      QNorm (85121 : ℚ_[3]) ((↑(aeval z numLPoly) : ℚ_[3]) / (denL : ℚ_[3])) := by
  obtain ⟨z,hz,hc⟩ := common_at3
  refine ⟨z,hz,?_⟩
  have ha : (-1 : ℤ) + -1 = -2 := by decide
  exact norm_of_square _ (square_unit (n:= -1) (ha.symm ▸ hc) IsSquare.one (by decide))

theorem negative_at71_norm : QNorm (85121 : ℚ_[71]) (-9936764928/15625) := by
  have hx := residue_digit ((-9936764928 : ℤ) : ℤ_[71]) (c:=28)
    (by rw [map_intCast]; decide) (by decide)
  have hy := residue_digit ((15625 : ℤ) : ℤ_[71]) (c:=5)
    (by rw [map_intCast]; decide) (by decide)
  have hc : (28/5 : ZMod 71) = 34 := (div_eq_iff (by decide)).2 (by decide)
  have hd : PadicInt.toZMod (85121 : ℤ_[71]) ≠ 0 := by
    rw [map_ofNat]; decide
  have h := hx.div hy
  rw [hc] at h
  have e := norm_even_digit (n:=0) hd h (by decide)
  exact e

theorem minus_at13_nonnorm :
    ∃ z : ℤ_[13], aeval z f1027 = 0 ∧
      ¬ QNorm (79/19 : ℚ_[13]) ((↑(aeval z n1027) : ℚ_[13]) / (d1027 : ℚ_[13])) := by
  obtain ⟨z,hz,hc⟩ := minus_at13
  obtain ⟨u,hu⟩ := (residue_digit ((79 : ℤ) : ℤ_[13]) (c:=1)
      (by rw [map_intCast]; decide) (by decide)).div
      (residue_digit ((19 : ℤ) : ℤ_[13]) (c:=6) (by rw [map_intCast]; decide) (by decide))
  obtain ⟨d,hd,he⟩ := hu
  have hd' : ¬ IsSquare (PadicInt.toZMod d) := by
    rw [hd, show (1/6 : ZMod 13) = 11 from (div_eq_iff (by decide)).2 (by decide)]
    exact nonsquare_test (by intro x; fin_cases x <;> decide)
  have he' : (79/19 : ℚ_[13]) = (d : ℚ_[13]) := by
    rw [sub_self,zpow_zero,one_mul] at he
    exact he
  refine ⟨z,hz,?_⟩
  rw [he']
  exact unramified_obstruction hd' hc.ne_zero (by rw [hc.valuation]; decide)

theorem minus_at19_nonnorm :
    ∃ z : ℤ_[19], aeval z f1027 = 0 ∧
      ¬ QNorm (79/19 : ℚ_[19]) ((↑(aeval z n1027) : ℚ_[19]) / (d1027 : ℚ_[19])) := by
  obtain ⟨z,hz,hc⟩ := minus_at19
  let c : ℚ_[19] := (↑(aeval z n1027) : ℚ_[19]) / (d1027 : ℚ_[19])
  let b : ℚ_[19] := 79/19
  have hb : Digit b (-1) 3 := by
    refine ⟨by decide,79,by rw [map_ofNat]; decide,?_⟩
    simp [b, zpow_neg, div_eq_mul_inv, mul_comm]
    rfl
  have hneg : Digit (-b) (-1) (-3) := by
    obtain ⟨_,u,hu,he⟩ := hb
    exact ⟨by decide,-u,by simp [hu],by simp [he]⟩
  have hunit := hneg.mul hc
  have hnc : Digit (-b*c) 0 3 := by
    simpa only [show (-1+1 : ℤ)=0 by decide, show (-3*18 : ZMod 19)=3 by decide] using hunit
  have hr : ¬IsSquare (3 : ZMod 19) := nonsquare_test (by intro x; fin_cases x <;> decide)
  have hd : PadicInt.toZMod (79 : ℤ_[19]) ≠ 0 := by rw [map_ofNat]; decide
  have hob := ramified_obstruction (79 : ℤ_[19]) hd hnc hr
  have he : (↑(19 : ℕ) : ℚ_[19]) * (↑(79 : ℤ_[19]) : ℚ_[19]) = b*19^2 := by
    change (19 : ℚ_[19]) * 79 = (79/19)*19^2
    field_simp
  refine ⟨z,hz,fun h => hob ?_⟩
  obtain ⟨x,y,he'⟩ := norm_mul_neg h
  refine ⟨x,y/19,?_⟩
  change -b*c = x^2 - b*y^2 at he'
  rw [he,div_pow,he']
  have hn : (19 : ℚ_[19]) ≠ 0 := by norm_num
  field_simp

theorem minus_at2_nonnorm :
    ∃ r : ℤ_[2], 19*r^2 = 1027 ∧
      ¬ QNorm (79/19 : ℚ_[2]) ((↑(-262656*r-10621440 : ℤ_[2]) : ℚ_[2]) / (32/3)) := by
  obtain ⟨r,hr,hc⟩ := minus_at2
  obtain ⟨w,hw⟩ := minus_dyadic_squareclass
  refine ⟨r,hr,?_⟩
  rintro ⟨x,y,hy⟩
  let c : ℚ_[2] := (↑(-262656*r-10621440 : ℤ_[2]) : ℚ_[2]) / (32/3)
  have ht : ∀ u v : ZMod 2, u ≠ 0 ∨ v ≠ 0 →
      u^2 + PadicInt.toZMod (1 : ℤ_[2])*u*v + PadicInt.toZMod (-3 : ℤ_[2])*v^2 ≠ 0 := by
    intro u v
    have hm : PadicInt.toZMod (-3 : ℤ_[2]) = 1 := by rw [map_neg,map_ofNat]; decide
    rw [hm,map_one]
    have h01 (z : ZMod 2) : z = 0 ∨ z = 1 := by
      have hlt := ZMod.val_lt z
      have hz : z.val = 0 ∨ z.val = 1 := by omega
      rcases hz with he|he
      · exact Or.inl (by simpa [he] using (ZMod.natCast_zmod_val z).symm)
      · exact Or.inr (by simpa [he] using (ZMod.natCast_zmod_val z).symm)
    rcases h01 u with rfl|rfl <;> rcases h01 v with rfl|rfl <;> decide
  have he : c = (x-w*y)^2 + ((1 : ℤ_[2]) : ℚ_[2])*(x-w*y)*(2*w*y) +
      ((-3 : ℤ_[2]) : ℚ_[2])*(2*w*y)^2 := by
    change c = _ at hy
    rw [hy,hw]
    simp only [PadicInt.coe_one, PadicInt.coe_neg,
      show (↑(3 : ℤ_[2]) : ℚ_[2]) = 3 by rfl]
    ring
  have ev := anisotropic_even (1 : ℤ_[2]) (-3 : ℤ_[2]) ht
    (x-w*y) (2*w*y) (he ▸ hc.ne_zero)
  rw [← he, hc.valuation] at ev
  exact (by decide : ¬ Even (5 : ℤ)) ev

theorem positive_at79_nonnorm :
    ∃ z : ℤ_[79], aeval z octicPoly = 0 ∧
      let c := (↑(aeval z numCPoly) : ℚ_[79]) / (denC : ℚ_[79])
      ¬ QNorm ((-247*85121 : ℤ) : ℚ_[79]) c ∧
        ¬ QNorm ((-247*3617 : ℤ) : ℚ_[79]) c := by
  obtain ⟨z,hz,hc⟩ := positive_at79
  have hn : ¬ Even (((↑(aeval z numCPoly) : ℚ_[79]) / (denC : ℚ_[79])).valuation) := by
    rw [hc.valuation]; decide
  have h851 : PadicInt.toZMod ((-247*85121 : ℤ) : ℤ_[79]) = 15 := by rw [map_intCast]; decide
  have h361 : PadicInt.toZMod ((-247*3617 : ℤ) : ℤ_[79]) = 12 := by rw [map_intCast]; decide
  have ns851 : ¬ IsSquare (15 : ZMod 79) := nonsquare_test (by intro x; fin_cases x <;> decide)
  have ns361 : ¬ IsSquare (12 : ZMod 79) := nonsquare_test (by intro x; fin_cases x <;> decide)
  refine ⟨z,hz,?_⟩
  constructor
  · have h := unramified_obstruction (h851 ▸ ns851) hc.ne_zero hn
    simpa only [PadicInt.coe_intCast] using h
  · have h := unramified_obstruction (h361 ▸ ns361) hc.ne_zero hn
    simpa only [PadicInt.coe_intCast] using h

theorem positive_atReal_nonnorm :
    ∃ z : ℝ, realF z = 0 ∧
      ¬ QNorm (-247*85121 : ℝ) (realNum z / denC) ∧
      ¬ QNorm (-247*3617 : ℝ) (realNum z / denC) := by
  obtain ⟨z,_,hz,hc⟩ := real_place
  exact ⟨z,hz,norm_real (by norm_num) (by linarith),norm_real (by norm_num) (by linarith)⟩

theorem joint_at85121_nonnorm :
    ∃ z : ℤ_[85121], aeval z octicPoly = 0 ∧ PadicInt.toZMod z = 48048 ∧
      ¬ QNorm (-247*85121 : ℚ_[85121]) ((↑(aeval z numCPoly) : ℚ_[85121]) / (denC : ℚ_[85121])) ∧
      ¬ QNorm (85121 : ℚ_[85121]) ((↑(aeval z numLPoly) : ℚ_[85121]) / (denL : ℚ_[85121])) := by
  obtain ⟨_,_,hx,hd,hc,hl⟩ := seed85121
  obtain ⟨z,hz,ha⟩ := lift_octic (p:=85121) 48048 hx
    (by change slope 48048 % 85121 ≠ 0; rw [hd]; decide)
  have dc : Digit ((↑(aeval z numCPoly) : ℚ_[85121]) / (denC : ℚ_[85121])) 0 32170 :=
    value_digit numCPoly ha (by simpa [Value] using hc) (by decide)
  have dl : Digit ((↑(aeval z numLPoly) : ℚ_[85121]) / (denL : ℚ_[85121])) 0 68256 :=
    value_digit numLPoly ha (by simpa [Value] using hl) (by decide)
  have h1 : PadicInt.toZMod ((-247 : ℤ) : ℤ_[85121]) ≠ 0 := by rw [map_intCast]; decide
  have h2 : PadicInt.toZMod (1 : ℤ_[85121]) ≠ 0 := by simp
  refine ⟨z,hz,ha,?_,?_⟩
  · have h := ramified_obstruction _ h1 dc nonsquare_85121_32170
    change ¬ QNorm ((85121 : ℚ_[85121]) * (-247)) _ at h
    rwa [mul_comm] at h
  · simpa using ramified_obstruction _ h2 dl nonsquare_85121_68256

theorem positive_at3617_nonnorm :
    ∀ a : ℤ, (a = 1100 ∨ a = 2289) →
      ∃ z : ℤ_[3617], aeval z octicPoly = 0 ∧ PadicInt.toZMod z = (a : ZMod 3617) ∧
        ¬ QNorm (-247*3617 : ℚ_[3617]) ((↑(aeval z numCPoly) : ℚ_[3617]) / (denC : ℚ_[3617])) := by
  obtain ⟨_,_,hx,hd,hc,hy,he,hf⟩ := seed3617
  have prove (a r : ℤ) (h0 : octic a % 3617 = 0) (h1 : slope a % 3617 ≠ 0)
      (h2 : Value 3617 a r numC denC) (h3 : ¬IsSquare (r : ZMod 3617)) :
      ∃ z : ℤ_[3617], aeval z octicPoly = 0 ∧ PadicInt.toZMod z = (a : ZMod 3617) ∧
        ¬ QNorm (-247*3617 : ℚ_[3617]) ((↑(aeval z numCPoly) : ℚ_[3617]) / (denC : ℚ_[3617])) := by
    obtain ⟨z,hz,ha⟩ := lift_octic (p:=3617) a h0 h1
    have nr : (r : ZMod 3617) ≠ 0 := by intro h; exact h3 (h.symm ▸ IsSquare.zero)
    have h4 : PadicInt.toZMod ((-247 : ℤ) : ℤ_[3617]) ≠ 0 := by rw [map_intCast]; decide
    have dig := value_digit numCPoly ha (by simpa [Value] using h2) nr
    refine ⟨z,hz,ha,?_⟩
    have h := ramified_obstruction _ h4 dig h3
    change ¬ QNorm ((3617 : ℚ_[3617]) * (-247)) _ at h
    rwa [mul_comm] at h
  rintro a (rfl|rfl)
  · exact prove 1100 1497 hx (by rw [hd]; decide) hc (by simpa using nonsquare_3617_1497)
  · exact prove 2289 1474 hy (by rw [he]; decide) hf (by simpa using nonsquare_3617_1474)

#print axioms negative_at3_norm
#print axioms negative_at71_norm
#print axioms minus_at13_nonnorm
#print axioms minus_at19_nonnorm
#print axioms minus_at2_nonnorm
#print axioms positive_at79_nonnorm
#print axioms positive_atReal_nonnorm
#print axioms joint_at85121_nonnorm
#print axioms positive_at3617_nonnorm

end
end Seven.Tower.Pairing
