import GuardGrowth.Periodic
import GuardGrowth.Rates
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed

namespace Width.GuardGrowth

open Filter
open scoped Classical Matrix.Norms.Operator Matrix BigOperators Topology ENNReal NNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def radius (P : Matrix I I ℕ) : ℝ := gelfandRadius (complexMatrix P)

theorem radius_spectral (P : Matrix I I ℕ) :
    spectralRadius ℂ (complexMatrix P) = ENNReal.ofReal (radius P) :=
  spectrum.spectralRadius_eq_gelfandRadius _

theorem radius_ne [Nonempty I] (PF : PerronFrobenius I)
    {τ : ℝ} (hτ : 0 < τ) (hc : ConjugateAbove τ) (P : Matrix I I ℕ)
    {n : ℕ} (hn : 0 < n) : radius P ≠ τ^n := by
  intro he
  have hR := (radius_spectral P).trans (congrArg ENNReal.ofReal he)
  have hle (z : ℂ) (hz : z ∈ spectrum ℂ (complexMatrix P)) : ‖z‖ ≤ τ^n := by
    apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hτ.le n)).mp
    rw [ofReal_norm,← hR,spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun w _ => ‖w‖ₑ) z hz
  obtain ⟨z,hz,hmax⟩ := spectrum.exists_eNorm_eq_spectralRadius (complexMatrix P)
  refine periodic_radius_ne PF hτ hc P hn hle ⟨z,hz,?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (pow_nonneg hτ.le n)).mp
  rw [ofReal_norm,hmax,hR]

theorem complex_pow_entry (P : Matrix I I ℕ) (n : ℕ) (i j : I) :
    ‖(complexMatrix P ^ n) i j‖ = ((P ^ n) i j : ℝ) := by
  rw [complexMatrix,← Matrix.map_pow P (Nat.castRingHom ℂ) n]
  simp

theorem norm_pow_le_sum (P : Matrix I I ℕ) (n : ℕ) :
    ‖complexMatrix P ^ n‖ ≤ (entrySum (P ^ n) : ℝ) := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j, ‖(complexMatrix P ^ n) i j‖₊) ≤
      (entrySum (P ^ n) : ℝ≥0) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum,NNReal.coe_natCast]
    simp only [coe_nnNorm,complex_pow_entry]
    have hle : ∑ j, (P ^ n) i j ≤ entrySum (P ^ n) :=
      Finset.single_le_sum (f := fun i => ∑ j, (P ^ n) i j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast hle
  simpa only [NNReal.coe_natCast] using NNReal.coe_le_coe.mpr h

theorem entry_le_norm_pow (P : Matrix I I ℕ) (n : ℕ) (i j : I) :
    ((P ^ n) i j : ℝ) ≤ ‖complexMatrix P ^ n‖ := by
  rw [← complex_pow_entry]
  exact Matrix.norm_apply_le_linfty_opNorm _ _ _

/-- The arithmetic obstruction rules out the finiteness property at equality
for the actual finite family of lifted matrices. -/
theorem no_finiteness_at_theta {A S : Type*} [Fintype A] [Fintype S]
    {r : A → A → Prop} (s : S) (PF : PerronFrobenius (GuardNode r s × S))
    {τ : ℝ} (hτ : 0 < τ) (hc : ConjugateAbove τ) (he : upperRate (codeMax r s) = τ)
    (f : ℕ → GuardLetter r s) {n : ℕ} (hn : 0 < n) :
    radius (matrixWord (fun i => (f i).lifted) n) ^ (n : ℝ)⁻¹ ≠ upperRate (codeMax r s) := by
  have : Nonempty (GuardNode r s × S) := ⟨(baseNode r s,s)⟩
  intro h
  rw [he] at h
  have hh := congrArg (fun y : ℝ => y^n) h
  rw [Real.rpow_inv_natCast_pow (show 0 ≤ radius (matrixWord (fun i => (f i).lifted) n)
    from gelfandRadius_nonneg _) hn.ne'] at hh
  exact radius_ne PF hτ hc _ hn hh

#print axioms radius_ne
#print axioms no_finiteness_at_theta

end Width.GuardGrowth
