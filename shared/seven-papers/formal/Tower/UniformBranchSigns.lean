import Tower.UniformPadicSign
import Tower.UniformInertOld

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField
noncomputable section

lemma thetaInt_norm (a : Side) :
    Algebra.norm ℚ (thetaInt a : K a) = if a = .J then -71 else 297 := by
  rw [← Algebra.coe_norm_int,norm a]
  cases a <;> decide +kernel

lemma generalBranch_norm (a : Side) {d : ℤ} (nd : d ≠ 0) :
    normMap a (generalBranch a d) = cl (if a = .J then (-71:ℚ) else 297) := by
  have nz : (-(d:K a)*theta a) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr nd)) (theta_ne_zero a)
  have eq : generalBranch a d = cl (-(d:K a)*theta a) := by
    change cl (algebraMap (O a) (K a) (-(d : O a) * thetaInt a)) = _
    rw [map_mul,map_neg,map_intCast]
    exact congrArg cl (congrArg (-(d:K a) * ·) (thetaInt_val a))
  rw [eq,normMap_cl _ nz,map_mul,← thetaInt_val,thetaInt_norm]
  rw [← show algebraMap ℚ (K a) (-(d:ℚ)) = -(d:K a) by simp,
    Algebra.norm_algebraMap,degree,cl_mul (pow_ne_zero _ (neg_ne_zero.mpr (Int.cast_ne_zero.mpr nd)))
      (by cases a <;> decide)]
  have sqr : cl ((-(d:ℚ))^4) = 1 := (cl_eq _).mpr ⟨(-(d:ℚ))^2,by ring⟩
  rw [sqr,one_mul]

theorem FullPrimeFamily.branch_norm_sign {B : Built} (F : FullPrimeFamily B) {p : ℕ}
    (hp : F.family.D.good p) {d : ℤ} (nd : d ≠ 0) (a : Side) :
    @rationalUnitSign p ⟨F.family.D.prime p hp⟩ (normMap a (generalBranch a d)) =
      tok (a == .B) := by
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  have h := F.five p hp
  have large := F.family.prime_large hp
  have nz (m : ℕ) (pos : 0 < m) (small : m ≤ 297) : ((m:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,Ne,CharP.cast_eq_zero_iff (ZMod p)]
    exact Nat.not_dvd_of_pos_of_lt pos (by omega)
  rw [generalBranch_norm a nd]
  cases a
  · change rationalUnitSign p (cl (-71 : ℚ)) = 1
    have n : ((-71:ℤ):ZMod p) ≠ 0 := by
      rw [Int.cast_neg,neg_ne_zero]
      exact nz 71 (by decide) (by decide)
    have signs : legendreSym p (-71) = 1 := by
      rw [show (-71:ℤ) = (-1)*71 by decide, legendreSym.mul,h.1,h.2.2.2.2,mul_one]
    simpa [signs] using rationalSign_int p (-71) n
  · change rationalUnitSign p (cl (297 : ℚ)) = tok true
    have n : ((297:ℤ):ZMod p) ≠ 0 := nz 297 (by decide) (by decide)
    have signs : legendreSym p 297 = -1 := by
      rw [show (297:ℤ) = 3*3*3*11 by decide]
      simp only [legendreSym.mul,h.2.2.1,h.2.2.2.1]
      norm_num
    simpa [signs] using rationalSign_int p 297 n

#print axioms FullPrimeFamily.branch_norm_sign
end
end Seven.Tower.Uniform
