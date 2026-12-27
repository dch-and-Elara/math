import Tower.Conclusion
import Tower.NormRoots
import Mathlib.RingTheory.Norm.Basic

namespace Seven.Tower.Primes.Data
open Seven.Radicals IntermediateField Polynomial
noncomputable section
attribute [local instance] normNumberField
variable (F : Data) (n : ℕ) (z : L)

abbrev RootField := IntermediateField.adjoin (F.K n) ({theta z} : Set L)
def alpha : F.RootField n z := IntermediateField.AdjoinSimple.gen (F.K n) (theta z)

theorem inverse_model (h : originalModel z = 0) :
    (425 + 985*theta z + 387*theta z^2 - 5*theta z^3)/128 = z := by
  rw [div_eq_iff (by norm_num : (128:L) ≠ 0)]
  unfold originalModel at h
  unfold theta
  linear_combination (-20480*z^5 + 97280*z^4 - 24320*z^3 - 314048*z^2 +
    139520*z + 189568)*h

theorem root_eq_ext (h : originalModel z = 0) :
    (F.RootField n z).restrictScalars ℚ = Seven.Radicals.ext (F.K n) z := by
  unfold RootField
  rw [IntermediateField.restrictScalars_adjoin]
  change Seven.Radicals.ext (F.K n) (theta z) = _
  apply le_antisymm
  · apply adjunction (below _ _)
    have hz := Seven.Radicals.root (F.K n) z
    exact add_mem (sub_mem (sub_mem (mul_mem (ofNat_mem _ _) (pow_mem hz 3))
      (mul_mem (ofNat_mem _ _) (pow_mem hz 2))) (mul_mem (ofNat_mem _ _) hz)) (ofNat_mem _ _)
  · apply adjunction (below _ _)
    have ht := Seven.Radicals.root (F.K n) (theta z)
    have hm := div_mem (sub_mem (add_mem (add_mem (ofNat_mem _ 425)
      (mul_mem (ofNat_mem _ 985) ht)) (mul_mem (ofNat_mem _ 387) (pow_mem ht 2)))
        (mul_mem (ofNat_mem _ 5) (pow_mem ht 3))) (ofNat_mem _ 128)
    rwa [inverse_model z h] at hm

theorem root_minpoly (avoid : ¬ F.good 85121) (h : originalModel z = 0) :
    minpoly (F.K n) (theta z) = F.branchPoly n := by
  have hm : (F.branchPoly n).Monic := by unfold branchPoly; monicity!
  have ha : aeval (theta z) (F.branchPoly n) = 0 := by
    simpa [quartic, branchPoly,map_ofNat] using model_change z h
  exact (minpoly.eq_of_irreducible_of_monic (F.branch_irreducible avoid n) ha hm).symm

theorem root_integral (h : originalModel z = 0) : IsIntegral (F.K n) (theta z) := by
  refine ⟨F.branchPoly n,by unfold branchPoly; monicity!,?_⟩
  simpa [quartic,branchPoly,map_ofNat] using model_change z h

theorem root_dimension (avoid : ¬ F.good 85121) (h : originalModel z = 0) :
    Module.finrank (F.K n) (F.RootField n z) = 4 := by
  rw [RootField,IntermediateField.adjoin.finrank (F.root_integral n z h),
    F.root_minpoly n z avoid h]
  unfold branchPoly; compute_degree!

theorem root_norm (avoid : ¬ F.good 85121) (h : originalModel z = 0) :
    Algebra.norm (F.K n) (F.alpha n z) = -71 := by
  have hi := F.root_integral n z h
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  rw [adjoin.powerBasis_gen,adjoin.powerBasis_dim,IntermediateField.minpoly_gen,
    F.root_minpoly n z avoid h] at hn
  have hd : (F.branchPoly n).natDegree = 4 := by unfold branchPoly; compute_degree!
  rw [hd,Polynomial.coeff_zero_eq_eval_zero] at hn
  norm_num [branchPoly,alpha] at hn ⊢
  exact hn

def twistedRoot (d : F.K n) : F.RootField n z :=
  algebraMap (F.K n) (F.RootField n z) (-d) * F.alpha n z

theorem twisted_norm (avoid : ¬ F.good 85121) (h : originalModel z = 0) (d : F.K n) :
    Algebra.norm (F.K n) (F.twistedRoot n z d) = -71*d^4 := by
  let _ : Module.Finite (F.K n) (F.RootField n z) :=
    Module.finite_of_finrank_pos (by rw [F.root_dimension n z avoid h]; decide)
  rw [twistedRoot,map_mul,Algebra.norm_algebraMap,F.root_norm n z avoid h,
    F.root_dimension n z avoid h]
  ring

theorem twisted_nonsquare (avoid : ¬ F.good 85121) (h : originalModel z = 0)
    {d : F.K n} (hd : d ≠ 0) : ¬ IsSquare (F.twistedRoot n z d) := by
  rintro ⟨y,hy⟩
  have hn := F.twisted_norm n z avoid h d
  rw [hy,map_mul] at hn
  apply F.branch_norm avoid n
  refine ⟨Algebra.norm (F.K n) y / d^2,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hd) : d^2*d^2 ≠ 0), hn]
  ring

end
#print axioms root_norm
#print axioms twisted_nonsquare
end Seven.Tower.Primes.Data
