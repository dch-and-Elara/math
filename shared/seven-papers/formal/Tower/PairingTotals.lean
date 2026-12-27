import Tower.PairingVanishing
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Numerical local and global invariants of the explicit cyclic representatives.
The Cassels–Tate identification also requires the curve and Sha comparison. -/
namespace Seven.Tower.Pairing
open Polynomial Seed
noncomputable section

abbrev QmodZ := AddCircle (1 : ℚ)

def halfInvariant : QmodZ := ((1/2 : ℚ) : QmodZ)

theorem half_ne_zero : halfInvariant ≠ 0 := by
  intro h
  change ((1/2 : ℚ) : AddCircle (1 : ℚ)) = 0 at h
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (p:=(1:ℚ))).mp h
  have hrat : (m : ℚ) = 1/2 := by simpa [zsmul_eq_mul] using hm
  have h2 : (2*m : ℤ) = 1 := by
    exact_mod_cast (show (2:ℚ) * (m:ℚ) = 1 by linarith)
  omega

theorem half_add_half : halfInvariant + halfInvariant = 0 := by
  rw [halfInvariant, ← AddCircle.coe_add, show (1/2 : ℚ)+1/2 = 1 by norm_num]
  exact AddCircle.coe_period (p:=(1:ℚ))

open Classical in
/-- Numerical invariant of a nonzero cyclic representative over a local
field, with the norm class normalized to zero. -/
def cyclicInvariant {K : Type*} [Field K] (d c : K) : QmodZ :=
  if QNorm d c then 0 else halfInvariant

theorem inv_zero {K : Type*} [Field K] {d c : K} (h : QNorm d c) :
    cyclicInvariant d c = 0 := by simp [cyclicInvariant,h]

theorem inv_half {K : Type*} [Field K] {d c : K} (h : ¬ QNorm d c) :
    cyclicInvariant d c = halfInvariant := by simp [cyclicInvariant,h]

/-- No remaining odd good prime contributes once the normalized local
cochain has an integral-unit representative. -/
theorem invariant_of_unit_cocycle {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (d : ℤ_[p]) (hd : IsUnit d) (q : (QuadraticAlgebra ℤ_[p] d 0)ˣ)
    (h : star (q : QuadraticAlgebra ℤ_[p] d 0) = (q : QuadraticAlgebra ℤ_[p] d 0)) :
    ∃ u : ℤ_[p]ˣ,
      (q : QuadraticAlgebra ℤ_[p] d 0) = algebraMap _ _ (u : ℤ_[p]) ∧
      cyclicInvariant (d : ℚ_[p]) ((u : ℤ_[p]) : ℚ_[p]) = 0 := by
  obtain ⟨u,hu⟩ := fixed_integral_unit d q h
  exact ⟨u,hu,inv_zero (good_unit_norm hp d u hd u.isUnit)⟩

local instance totalsPrimeTwo : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance totalsPrimeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance totalsPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance totalsPrimeNineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance totalsPrimeSeventyOne : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance totalsPrimeSeventyNine : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance totalsPrime85121 : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
local instance totalsPrime3617 : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩

/-- Sum of the three explicit representatives for −79. -/
theorem minus_sum :
    ∃ (r : ℤ_[2]) (x : ℤ_[13]) (y : ℤ_[19]),
      19*r^2 = 1027 ∧ aeval x f1027 = 0 ∧ aeval y f1027 = 0 ∧
      cyclicInvariant (79/19 : ℚ_[2]) ((↑(-262656*r-10621440 : ℤ_[2]) : ℚ_[2]) / (32/3)) +
      cyclicInvariant (79/19 : ℚ_[13]) ((↑(aeval x n1027) : ℚ_[13]) / (d1027 : ℚ_[13])) +
      cyclicInvariant (79/19 : ℚ_[19]) ((↑(aeval y n1027) : ℚ_[19]) / (d1027 : ℚ_[19])) =
        halfInvariant := by
  obtain ⟨r,hr,h2⟩ := minus_at2_nonnorm
  obtain ⟨x,hx,h13⟩ := minus_at13_nonnorm
  obtain ⟨y,hy,h19⟩ := minus_at19_nonnorm
  exact ⟨r,x,y,hr,hx,hy,by rw [inv_half h2,inv_half h13,inv_half h19,half_add_half,zero_add]⟩

/-- The negative seed and the first positive seed use a single lifted auxiliary root. -/
theorem joint_sums :
    ∃ (t : ℤ_[3]) (u : ℤ_[79]) (x : ℝ) (z : ℤ_[85121]),
      aeval t octicPoly = 0 ∧ aeval u octicPoly = 0 ∧ realF x = 0 ∧
      aeval z octicPoly = 0 ∧ PadicInt.toZMod z = 48048 ∧
      (cyclicInvariant (85121 : ℚ_[3]) ((↑(aeval t numLPoly) : ℚ_[3]) / (denL : ℚ_[3])) +
        cyclicInvariant (85121 : ℚ_[71]) (-9936764928/15625) +
        cyclicInvariant (85121 : ℚ_[85121])
          ((↑(aeval z numLPoly) : ℚ_[85121]) / (denL : ℚ_[85121])) = halfInvariant) ∧
      (cyclicInvariant ((-247*85121 : ℤ) : ℚ_[79])
        ((↑(aeval u numCPoly) : ℚ_[79]) / (denC : ℚ_[79])) +
        cyclicInvariant (-247*85121 : ℝ) (realNum x / denC) +
        cyclicInvariant (-247*85121 : ℚ_[85121])
          ((↑(aeval z numCPoly) : ℚ_[85121]) / (denC : ℚ_[85121])) = halfInvariant) := by
  obtain ⟨t,ht,h3⟩ := negative_at3_norm
  obtain ⟨u,hu,h79,_⟩ := positive_at79_nonnorm
  obtain ⟨x,hx,hi,_⟩ := positive_atReal_nonnorm
  obtain ⟨z,hz,ha,hc,hl⟩ := joint_at85121_nonnorm
  refine ⟨t,u,x,z,ht,hu,hx,hz,ha,?_,?_⟩
  · rw [inv_zero h3,inv_zero negative_at71_norm,inv_half hl,zero_add,zero_add]
  · rw [inv_half h79,inv_half hi,inv_half hc,half_add_half,zero_add]

/-- The supplemental positive seed may use either certified residue root. -/
theorem supplement_sum (a : ℤ) (ha : a = 1100 ∨ a = 2289) :
    ∃ (u : ℤ_[79]) (x : ℝ) (z : ℤ_[3617]),
      aeval u octicPoly = 0 ∧ realF x = 0 ∧ aeval z octicPoly = 0 ∧
      PadicInt.toZMod z = (a : ZMod 3617) ∧
      cyclicInvariant ((-247*3617 : ℤ) : ℚ_[79])
        ((↑(aeval u numCPoly) : ℚ_[79]) / (denC : ℚ_[79])) +
      cyclicInvariant (-247*3617 : ℝ) (realNum x / denC) +
      cyclicInvariant (-247*3617 : ℚ_[3617])
        ((↑(aeval z numCPoly) : ℚ_[3617]) / (denC : ℚ_[3617])) = halfInvariant := by
  obtain ⟨u,hu,_,h79⟩ := positive_at79_nonnorm
  obtain ⟨x,hx,_,hi⟩ := positive_atReal_nonnorm
  obtain ⟨z,hz,ha',hc⟩ := positive_at3617_nonnorm a ha
  exact ⟨u,x,z,hu,hx,hz,ha',by rw [inv_half h79,inv_half hi,inv_half hc,half_add_half,zero_add]⟩

#print axioms minus_sum
#print axioms joint_sums
#print axioms supplement_sum
#print axioms invariant_of_unit_cocycle
end
end Seven.Tower.Pairing
