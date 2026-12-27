import Tower.OddPlaces
import Tower.RealPlace
import Mathlib.Tactic

namespace Seven.Tower.Pairing
open Polynomial Seed
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {p : ℕ} [Fact p.Prime]

/-- A nonzero local scalar, with exact exponent and leading residue. -/
def Digit (x : ℚ_[p]) (n : ℤ) (c : ZMod p) : Prop :=
  c ≠ 0 ∧ ∃ u : ℤ_[p], PadicInt.toZMod u = c ∧ x = (p : ℚ_[p])^n * (u : ℚ_[p])

theorem unit_of_residue {u : ℤ_[p]} (h : PadicInt.toZMod u ≠ 0) : IsUnit u := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (toZMod_eq_zero u).2 h))

theorem Digit.ne_zero {x : ℚ_[p]} {n : ℤ} {c : ZMod p} (h : Digit x n c) : x ≠ 0 := by
  obtain ⟨hc,u,hu,rfl⟩ := h
  exact mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    (PadicInt.coe_ne_zero.mpr (unit_of_residue (hu ▸ hc)).ne_zero)

theorem Digit.valuation {x : ℚ_[p]} {n : ℤ} {c : ZMod p} (h : Digit x n c) :
    x.valuation = n := by
  obtain ⟨hc,u,hu,rfl⟩ := h
  have hu' := unit_of_residue (hu ▸ hc)
  have hn : (u : ℚ_[p]).valuation = 0 := by
    have eq := Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.mpr hu'.ne_zero)
    rw [← PadicInt.norm_def, PadicInt.isUnit_iff.mp hu', ← zpow_zero (p : ℝ)] at eq
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have he := (zpow_right_inj₀ (by positivity : (0 : ℝ) < p) hp.ne').mp eq
    omega
  rw [Padic.valuation_mul (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    (PadicInt.coe_ne_zero.mpr hu'.ne_zero), Padic.valuation_zpow, Padic.valuation_p, hn]
  ring

theorem Digit.mul {x y : ℚ_[p]} {n m : ℤ} {c d : ZMod p}
    (hx : Digit x n c) (hy : Digit y m d) : Digit (x*y) (n+m) (c*d) := by
  obtain ⟨hc,u,hu,rfl⟩ := hx
  obtain ⟨hd,v,hv,rfl⟩ := hy
  refine ⟨mul_ne_zero hc hd,u*v,by simp [hu,hv],?_⟩
  rw [PadicInt.coe_mul, zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  ring

theorem Digit.inv {x : ℚ_[p]} {n : ℤ} {c : ZMod p} (hx : Digit x n c) :
    Digit x⁻¹ (-n) c⁻¹ := by
  obtain ⟨hc,u,hu,rfl⟩ := hx
  let a := (unit_of_residue (hu ▸ hc)).unit
  have ha : (a : ℤ_[p]) = u := IsUnit.unit_spec _
  have hprod : ((↑(a⁻¹) : ℤ_[p]) * u) = 1 := by rw [← ha]; exact a.inv_val
  have hres := congrArg PadicInt.toZMod hprod
  have hfield := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hprod
  simp only [map_mul, map_one, hu] at hres
  simp only [PadicInt.coe_mul, PadicInt.coe_one] at hfield
  refine ⟨inv_ne_zero hc, ↑(a⁻¹), eq_inv_of_mul_eq_one_left hres, ?_⟩
  rw [mul_inv, zpow_neg, eq_inv_of_mul_eq_one_left hfield]

theorem Digit.div {x y : ℚ_[p]} {n m : ℤ} {c d : ZMod p}
    (hx : Digit x n c) (hy : Digit y m d) : Digit (x/y) (n-m) (c/d) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hx.mul hy.inv

theorem residue_digit (u : ℤ_[p]) {c : ZMod p} (hu : PadicInt.toZMod u = c)
    (hc : c ≠ 0) : Digit (u : ℚ_[p]) 0 c :=
  ⟨hc,u,hu,by simp⟩

theorem digit_of_mod (z : ℤ_[p]) (n : ℕ) (r : ℤ)
    (h : PadicInt.toZModPow (n+1) z = ((p:ℤ)^n*r : ℤ))
    (hr : (r : ZMod p) ≠ 0) : Digit (z : ℚ_[p]) n (r : ZMod p) := by
  have hd : (p : ℤ_[p])^(n+1) ∣ z - (p : ℤ_[p])^n * (r : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simpa [Int.cast_mul, Int.cast_pow] using sub_eq_zero.mpr h
  obtain ⟨w,hw⟩ := hd
  refine ⟨hr,(r : ℤ_[p]) + p*w, ?_, ?_⟩
  · simp
  · rw [zpow_natCast, ← PadicInt.coe_natCast, ← PadicInt.coe_pow, ← PadicInt.coe_mul]
    congr 1
    linear_combination hw

local instance pairingLocalPrime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance pairingLocalPrime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance pairingLocalPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance pairingLocalPrime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance pairingLocalPrime79 : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance pairingLocalPrime71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance pairingLocalPrime85121 : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
local instance pairingLocalPrime3617 : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩

private theorem splitAt (d a : ℤ) (h : (a^2-d) % p = 0) (hd : (2*a) % p ≠ 0) :
    IsSquare (d : ℚ_[p]) := by
  obtain ⟨w,hw,_⟩ := lift_root (p:=p) (X^2-C d) a (by simpa using h)
    (by simpa [derivative_pow] using hd)
  have he : w^2 = (d : ℤ_[p]) := by simpa [sub_eq_zero] using hw
  exact ⟨w, by rw [← sq, ← PadicInt.coe_pow, he, PadicInt.coe_intCast]⟩

private theorem twoSplit (k : ℤ) : IsSquare (((8*k+1:ℤ) : ℚ_[2])) := by
  obtain ⟨w,hw,_⟩ := lift_root (p:=2) (2*X^2+X-C k) (if k%2=0 then 0 else 1)
    (by split <;> simp <;> omega) (by split <;> norm_num [derivative_mul,derivative_pow])
  have he : 2*w^2+w-(k:ℤ_[2]) = 0 := by simpa [map_ofNat] using hw
  have ht : (1+4*w)^2 = ((8*k+1:ℤ):ℤ_[2]) := by push_cast;linear_combination 8*he
  exact ⟨↑(1+4*w),by rw [← sq,← PadicInt.coe_pow,ht,PadicInt.coe_intCast]⟩

private theorem dyadic_ratio :
    ∃ r : ℤ_[2], 19*r^2 = 1027 ∧ PadicInt.toZModPow 3 r = 1 ∧
      PadicInt.toZModPow 11 (-262656*r-10621440) = 1024 := by
  let R : ℤ[X] := 76*X^2+19*X-63
  obtain ⟨w,hw,_⟩ := lift_root (p:=2) R 1 (by norm_num [R])
    (by norm_num [R,derivative_mul,derivative_pow])
  refine ⟨1+8*w,?_,?_,?_⟩
  · simp only [R,map_sub,map_add,map_mul,map_ofNat,map_pow,aeval_X] at hw
    linear_combination 16*hw
  · have hz : (8:ZMod (2^3)) = 0 := by decide
    simp [map_ofNat,hz]
  · simp only [map_sub,map_neg,map_mul,map_add,map_one,map_ofNat]
    rw [mul_add,← mul_assoc,show -(262656:ZMod (2^11))*8 = 0 by decide,zero_mul,add_zero]
    decide

theorem positive_at79 :
    ∃ z : ℤ_[79], aeval z octicPoly = 0 ∧
      Digit ((↑(aeval z numCPoly : ℤ_[79]) : ℚ_[79]) / (denC : ℚ_[79])) 1 26 := by
  obtain ⟨z,hz,_,hnum,_⟩ := at79
  have h := (digit_of_mod (aeval z numCPoly) 1 75 (by exact hnum) (by decide)).div
    (residue_digit (denC : ℤ_[79]) (c:=12) (by rw [map_intCast]; decide) (by decide))
  have hc : ((75 : ℤ) : ZMod 79) / 12 = 26 := (div_eq_iff (by decide)).2 (by decide)
  rw [hc] at h
  exact ⟨z,hz,by simpa [PadicInt.coe_intCast] using h⟩

theorem common_at3 :
    ∃ z : ℤ_[3], aeval z octicPoly = 0 ∧
      Digit ((↑(aeval z numLPoly : ℤ_[3]) : ℚ_[3]) / (denL : ℚ_[3])) (-2) 1 := by
  obtain ⟨z,hz,hnum,hden⟩ := at3
  have h := (residue_digit _ hnum one_ne_zero).div
    (digit_of_mod (denL : ℤ_[3]) 2 1 (by exact hden) (by decide))
  exact ⟨z,hz,by simpa [PadicInt.coe_intCast] using h⟩

theorem minus_at13 :
    ∃ z : ℤ_[13], aeval z f1027 = 0 ∧
      Digit ((↑(aeval z n1027 : ℤ_[13]) : ℚ_[13]) / (d1027 : ℚ_[13])) 1 12 := by
  obtain ⟨z,hz,_,hnum,_⟩ := at13
  have h := (digit_of_mod (aeval z n1027) 1 (12*d1027)
      (by simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat, pow_one, mul_assoc] using hnum) (by decide)).div
    (residue_digit (d1027 : ℤ_[13]) (c:=(d1027 : ZMod 13)) (map_intCast _ _) (by decide))
  have hc : (((12*d1027 : ℤ) : ZMod 13) / d1027) = 12 := (div_eq_iff (by decide)).2 (by decide)
  rw [hc] at h
  exact ⟨z,hz,by simpa [PadicInt.coe_intCast] using h⟩

theorem minus_at19 :
    ∃ z : ℤ_[19], aeval z f1027 = 0 ∧
      Digit ((↑(aeval z n1027 : ℤ_[19]) : ℚ_[19]) / (d1027 : ℚ_[19])) 1 18 := by
  obtain ⟨z,hz,_,hnum,_⟩ := at19
  have h := (digit_of_mod (aeval z n1027) 1 (18*d1027)
      (by simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat, pow_one, mul_assoc] using hnum) (by decide)).div
    (residue_digit (d1027 : ℤ_[19]) (c:=(d1027 : ZMod 19)) (map_intCast _ _) (by decide))
  have hc : (((18*d1027 : ℤ) : ZMod 19) / d1027) = 18 := (div_eq_iff (by decide)).2 (by decide)
  rw [hc] at h
  exact ⟨z,hz,by simpa [PadicInt.coe_intCast] using h⟩

theorem minus_at2 :
    ∃ r : ℤ_[2], 19*r^2 = 1027 ∧
      Digit ((↑(-262656*r-10621440 : ℤ_[2]) : ℚ_[2]) / (32/3)) 5 1 := by
  obtain ⟨r,hr,_,hnum⟩ := dyadic_ratio
  have h := (digit_of_mod (-262656*r-10621440) 10 1 (by exact hnum) (by decide)).div
    ((digit_of_mod ((32 : ℤ) : ℤ_[2]) 5 1 (by rw [map_intCast]; decide) (by decide)).div
        (residue_digit ((3 : ℤ) : ℤ_[2]) (c:=1) (by rw [map_intCast]; decide) (by decide)))
  refine ⟨r,hr,?_⟩
  convert h using 1 <;> norm_num [PadicInt.coe_intCast, PadicInt.coe_natCast]
  rfl

theorem positive_split85121 (hp : p ∈ ([2,3,5,11,13,17,19,41,71] : List ℕ)) :
    IsSquare ((-79*85121 : ℤ) : ℚ_[p]) ∨ IsSquare ((-247*85121 : ℤ) : ℚ_[p]) := by
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by convert twoSplit (-840570) using 1; norm_num)
  · exact Or.inl (splitAt (-79*85121) 1 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*85121) 1 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*85121) 4 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*85121) 4 (by decide) (by decide))
  · exact Or.inr (splitAt (-247*85121) 4 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*85121) 4 (by decide) (by decide))
  · exact Or.inr (splitAt (-247*85121) 6 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*85121) 8 (by decide) (by decide))

theorem positive_split3617 (hp : p ∈ ([2,3,5,11,13,17,19,41,71] : List ℕ)) :
    IsSquare ((-79*3617 : ℤ) : ℚ_[p]) ∨ IsSquare ((-247*3617 : ℤ) : ℚ_[p]) := by
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by convert twoSplit (-35718) using 1; norm_num)
  · exact Or.inl (splitAt (-79*3617) 1 (by decide) (by decide))
  · exact Or.inr (splitAt (-247*3617) 1 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*3617) 2 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*3617) 6 (by decide) (by decide))
  · exact Or.inr (splitAt (-247*3617) 6 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*3617) 6 (by decide) (by decide))
  · exact Or.inr (splitAt (-247*3617) 14 (by decide) (by decide))
  · exact Or.inl (splitAt (-79*3617) 23 (by decide) (by decide))

theorem minus_split (hp : p ∈ ([3,5,11,17,41,71,79] : List ℕ)) :
    IsSquare (13 : ℚ_[p]) ∨ IsSquare ((79*19 : ℤ) : ℚ_[p]) := by
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by simpa using splitAt (p:=3) 13 1 (by decide) (by decide))
  · exact Or.inr (splitAt (79*19) 1 (by decide) (by decide))
  · exact Or.inr (splitAt (79*19) 4 (by decide) (by decide))
  · exact Or.inl (by simpa using splitAt (p:=17) 13 8 (by decide) (by decide))
  · exact Or.inr (splitAt (79*19) 5 (by decide) (by decide))
  · exact Or.inr (splitAt (79*19) 9 (by decide) (by decide))
  · exact Or.inl (by simpa using splitAt (p:=79) 13 31 (by decide) (by decide))

theorem minus_dyadic_squareclass :
    ∃ w : ℚ_[2], (79/19 : ℚ_[2]) = 13*w^2 := by
  have hs : IsSquare (19513 : ℚ_[2]) := by
    convert twoSplit 2439 using 1
    norm_num
  obtain ⟨s,hs⟩ := hs
  refine ⟨s/(19*13),?_⟩
  rw [← sq] at hs
  rw [div_pow, ← hs]
  norm_num

theorem common_split (hp : p ∈ ([2,5,11,13,17,19,41,79] : List ℕ)) :
    IsSquare (85121 : ℚ_[p]) := by
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · convert twoSplit 10640 using 1
    norm_num
  · exact splitAt 85121 1 (by decide) (by decide)
  · exact splitAt 85121 5 (by decide) (by decide)
  · exact splitAt 85121 6 (by decide) (by decide)
  · exact splitAt 85121 6 (by decide) (by decide)
  · exact splitAt 85121 1 (by decide) (by decide)
  · exact splitAt 85121 13 (by decide) (by decide)
  · exact splitAt 85121 14 (by decide) (by decide)

theorem split_real_characters : IsSquare (1/13 : ℝ) ∧ IsSquare (85121 : ℝ) := by
  constructor
  · exact ⟨Real.sqrt (1/13),by rw [← sq,Real.sq_sqrt (by norm_num)]⟩
  · exact ⟨Real.sqrt 85121,by rw [← sq,Real.sq_sqrt (by norm_num)]⟩

#print axioms Digit.valuation
#print axioms positive_at79
#print axioms common_at3
#print axioms minus_at2
#print axioms minus_at13
#print axioms minus_at19
#print axioms positive_split85121
#print axioms positive_split3617
#print axioms minus_split
#print axioms common_split
end
end Seven.Tower.Pairing
