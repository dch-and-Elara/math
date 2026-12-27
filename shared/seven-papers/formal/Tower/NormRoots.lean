import Tower.Quartic
import Tower.NormPlaces
import Mathlib.Tactic.ComputeDegree

open Polynomial IntermediateField Module
namespace Seven.Tower.Primes.Data
noncomputable section
attribute [local instance] normNumberField
variable (D : Data)

def branchPoly (n : ℕ) : (D.K n)[X] := X^4 - 76*X^3 - 306*X^2 - 316*X - 71

theorem branch_irreducible (avoid : ¬ D.good 85121) (n : ℕ) :
    Irreducible (D.branchPoly n) := by
  have hd : (D.branchPoly n).natDegree = 4 := by unfold branchPoly; compute_degree!
  have hm : (D.branchPoly n).Monic := by unfold branchPoly; monicity!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero L (D.branchPoly n)
    (by rw [degree_eq_natDegree hm.ne_zero,hd]; decide)
  have hq : quartic x = 0 := by simpa [quartic,branchPoly,map_ofNat] using hx
  have hi : IsIntegral (D.K n) x := ⟨_,hm,hx⟩
  have ht := D.quartic_degree avoid n x hq
  unfold Seven.Radicals.ext at ht
  rw [← IntermediateField.restrictScalars_adjoin] at ht
  have ht' : finrank ℚ (IntermediateField.adjoin (D.K n) {x}) = 4 * 2^n := ht
  rw [← Module.finrank_mul_finrank ℚ (D.K n),IntermediateField.adjoin.finrank hi,
    (D.tower avoid).2.1,mul_comm] at ht'
  have hn := Nat.eq_of_mul_eq_mul_right (show 0 < 2^n by positivity) ht'
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd _ _ hx) (hd.trans hn.symm).le]
  exact minpoly.irreducible hi

/-- The monic divisor encoding is the even branch-subset description
of hyperelliptic two-torsion, omitting the parity-determined root zero. -/
theorem divisor_cases (avoid : ¬ D.good 85121) (n : ℕ) (u : (D.K n)[X])
    (hu : u.Monic) (h : u ∣ D.branchPoly n) : u = 1 ∨ u = D.branchPoly n := by
  obtain ⟨v,hv⟩ := h
  rcases (D.branch_irreducible avoid n).isUnit_or_isUnit hv with e|e
  · exact .inl (hu.eq_one_of_isUnit e)
  have hm : (D.branchPoly n).Monic := by unfold branchPoly; monicity!
  have h' := eq_of_monic_of_dvd_of_natDegree_le hu hm (show u ∣ D.branchPoly n from ⟨v,hv⟩)
    (by rw [hv,natDegree_mul hu.ne_zero e.ne_zero,natDegree_eq_zero_of_isUnit e,Nat.add_zero])
  exact .inr h'.symm

end
#print axioms branch_irreducible
#print axioms divisor_cases
end Seven.Tower.Primes.Data
