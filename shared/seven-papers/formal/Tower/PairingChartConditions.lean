import Tower.PairingLocalComparison

namespace Seven.Tower.Pairing
open Polynomial Seed Seven.Mumford RationalSites
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
local instance : Fact (Nat.Prime 85121) := ⟨seed85121.1⟩
local instance : Fact (Nat.Prime 3617) := ⟨seed3617.1⟩

private theorem minus_parameter {p : ℕ} [Fact p.Prime] (m : ℤ_[p]) (hm : aeval m f1027 = 0) :
    ((↑(aeval m Seed.n1027) : ℚ_[p]) / (d1027 : ℚ_[p])) ≠ 0 := by
  obtain ⟨_,_,hs,hc⟩ := half1027_padic m hm
  rw [← hc]
  exact hs _ (by simp [support1027])

private theorem positive_parameter {p : ℕ} [Fact p.Prime] (m : ℤ_[p]) (hm : aeval m octicPoly = 0) :
    ((↑(aeval m numCPoly) : ℚ_[p]) / (denC : ℚ_[p])) ≠ 0 := by
  obtain ⟨_,_,hs,hc,_⟩ := half19_padic m hm
  rw [← hc]
  exact hs _ (by simp [support19])

private theorem positive_real_parameter (m : ℝ) (hm : realF m = 0) : realNum m / denC ≠ 0 := by
  rw [← (real19_eval m).2]
  exact support19_at_root m ((real19_eval m).1.trans hm) _ (by simp [support19])

private theorem common_parameter {p : ℕ} [Fact p.Prime] (m : ℤ_[p]) (hm : aeval m octicPoly = 0) :
    ((↑(aeval m numLPoly) : ℚ_[p]) / (denL : ℚ_[p])) ≠ 0 := by
  have hz : QPoly.eval (m : ℚ_[p]) octic19 = 0 := by
    rw [octic19_eval,aeval_padic,hm,PadicInt.coe_zero]
  obtain ⟨_,_,hs,_,hc⟩ := half19_padic m hm
  rw [← hc,← scalarL_checked.sound _ hz]
  exact hs _ (by simp [support19])

private theorem dyadic_parameter (r : ℤ_[2]) (hr : 19*r^2 = 1027) :
    ((↑(-262656*r-10621440 : ℤ_[2]) : ℚ_[2]) / (32/3)) ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro hz
  have hr' : (19 : ℚ_[2])*(r : ℚ_[2])^2 = 1027 := by
    simpa only [map_mul,map_pow,map_ofNat,PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]) hr
  have hz' : (-262656 : ℚ_[2])*(r : ℚ_[2]) - 10621440 = 0 := by
    exact_mod_cast hz
  have h : (r : ℚ_[2]) = -10621440/262656 := (eq_div_iff (by norm_num)).2 (by
    linear_combination -hz')
  rw [h] at hr'
  norm_num at hr'

namespace PairSeed

/-- The radicand in each row is the right source character in the
completion used by that row. -/
theorem ChartArithmetic.radicand_eq (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) :
    let row := (A.charts s).row i
    row.radicand = algebraMap ℚ (completion row.place) s.b := by
  cases s <;> fin_cases i
  · change (79/19 : ℚ_[2]) = algebraMap ℚ ℚ_[2] (79/19); norm_num
  · change (79/19 : ℚ_[13]) = algebraMap ℚ ℚ_[13] (79/19); norm_num
  · change (79/19 : ℚ_[19]) = algebraMap ℚ ℚ_[19] (79/19); norm_num
  · change (85121 : ℚ_[3]) = algebraMap ℚ ℚ_[3] 85121; norm_num
  · change (85121 : ℚ_[71]) = algebraMap ℚ ℚ_[71] 85121; norm_num
  · change (85121 : ℚ_[85121]) = algebraMap ℚ ℚ_[85121] 85121; norm_num
  · change ((-247 * (85121 : ℤ) : ℤ) : ℚ_[79]) = algebraMap ℚ ℚ_[79] (-247*85121); norm_num
  · change (-247*85121 : ℝ) = algebraMap ℚ ℝ (-247*85121); norm_num
  · change ((-247 * (85121 : ℤ) : ℤ) : ℚ_[85121]) = algebraMap ℚ ℚ_[85121] (-247*85121); norm_num
  · change ((-247 * (3617 : ℤ) : ℤ) : ℚ_[79]) = algebraMap ℚ ℚ_[79] (-247*3617); norm_num
  · change (-247*3617 : ℝ) = algebraMap ℚ ℝ (-247*3617); norm_num
  · change ((-247 * (3617 : ℤ) : ℤ) : ℚ_[3617]) = algebraMap ℚ ℚ_[3617] (-247*3617); norm_num

theorem ChartArithmetic.radicand_ne (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) :
    ((A.charts s).row i).radicand ≠ 0 := by
  rw [A.radicand_eq s i]
  exact (_root_.map_ne_zero (algebraMap ℚ _)).mpr s.b_ne

/-- All twelve base-field parameters are nonzero for the same roots used
in the invariant sum, including parameters in the norm class at 3 and 71. -/
theorem ChartArithmetic.parameter_ne (A : ChartArithmetic) (s : PairSeed) (i : Fin 3) :
    ((A.charts s).row i).parameter ≠ 0 := by
  cases s <;> fin_cases i
  · exact dyadic_parameter _ A.dyadicRoot
  · exact minus_parameter _ A.root13
  · exact minus_parameter _ A.root19
  · exact common_parameter _ A.root3
  · change (-9936764928/15625 : ℚ_[71]) ≠ 0
    norm_num
  · exact common_parameter _ A.root85121
  · exact positive_parameter _ A.root79
  · exact positive_real_parameter _ A.rootReal
  · exact positive_parameter _ A.root85121
  · exact positive_parameter _ A.supplementRoot79
  · exact positive_real_parameter _ A.supplementRootReal
  · exact positive_parameter _ A.root3617

end PairSeed

/-- The matching root is the actual localization of the right source
root. Nonzero and square conditions on the row are internally supplied. -/
def CyclicCups.from_right_character {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (A : PairSeed.ChartArithmetic) (s : PairSeed) (i : Fin 3)
    (u : B.Br ((A.charts s).row i).place)
    (h : let L := (A.charts s).row i
      F.represents L.place (cyclicCochain L.place (Jacobian.incl L.place (root s.b)) L.parameter) u) :
    CyclicCups F ((A.charts s).row i) u := by
  let L := (A.charts s).row i
  refine ⟨A.radicand_ne s i,A.parameter_ne s i,Jacobian.incl L.place (root s.b),?_,h⟩
  change _ = algebraMap (completion L.place) (LocalClosure L.place) (((A.charts s).row i).radicand)
  rw [A.radicand_eq s i]
  exact s.localB_root L.place

#print axioms PairSeed.ChartArithmetic.parameter_ne
#print axioms PairSeed.ChartArithmetic.radicand_ne
#print axioms CyclicCups.from_right_character
end
end Seven.Tower.Pairing
