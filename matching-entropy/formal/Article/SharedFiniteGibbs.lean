import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual finite Gibbs weights maximize Shannon entropy among laws
with equal scores (in particular among laws with a prescribed mean).
This is the unconditional relative entropy inequality, including zero
competitor masses, not an assumed maximum law. -/
namespace MFS.MatroidEntropyGeneral
open Finset
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J]

def finitePartition (s : J→ℝ) : ℝ := ∑ j,Real.exp (s j)

def finiteGibbs (s : J→ℝ) (j : J) : ℝ := Real.exp (s j)/finitePartition s

def naturalShannon (p : J→ℝ) : ℝ := ∑ j,-p j*Real.log (p j)

theorem finitePartition_pos [Nonempty J] (s : J→ℝ) : 0<finitePartition s :=
  Finset.sum_pos (fun j _=>Real.exp_pos (s j)) Finset.univ_nonempty

theorem finiteGibbs_positive [Nonempty J] (s : J→ℝ) (j : J) : 0<finiteGibbs s j :=
  div_pos (Real.exp_pos _) (finitePartition_pos s)

theorem finiteGibbs_sum_one [Nonempty J] (s : J→ℝ) : ∑ j,finiteGibbs s j=1 := by
  simp only [finiteGibbs,div_eq_mul_inv,←Finset.sum_mul]
  exact mul_inv_cancel₀ (finitePartition_pos s).ne'

theorem finiteGibbs_log [Nonempty J] (s : J→ℝ) (j : J) :
    Real.log (finiteGibbs s j)=s j-Real.log (finitePartition s) := by
  rw [finiteGibbs,Real.log_div (Real.exp_ne_zero _) (finitePartition_pos s).ne',Real.log_exp]

theorem entropy_term_le_cross_entropy {a b : ℝ} (ha : 0≤a) (hb : 0<b) :
    -a*Real.log a ≤ -a*Real.log b+(b-a) := by
  rcases ha.eq_or_lt with he|hpos
  · simp [←he,hb.le]
  have hL := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hpos)) ha
  rw [Real.log_div hb.ne' hpos.ne'] at hL
  have hMul : a*(b/a-1)=b-a := by field_simp
  rw [hMul] at hL
  linarith only [hL]

theorem finite_shannon_le_gibbs_dual [Nonempty J] (s p : J→ℝ)
    (hp : ∀ j,0≤p j) (h1 : ∑ j,p j=1) :
    naturalShannon p ≤ Real.log (finitePartition s) - ∑ j,p j*s j := by
  have h := Finset.sum_le_sum fun j (_ : j∈(univ : Finset J))=>
    entropy_term_le_cross_entropy (hp j) (finiteGibbs_positive s j)
  change naturalShannon p ≤ _ at h
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,finiteGibbs_sum_one,h1,sub_self,add_zero] at h
  refine h.trans_eq ?_
  calc
    (∑ j,-p j*Real.log (finiteGibbs s j)) =
        ∑ j,(p j*Real.log (finitePartition s)-p j*s j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [finiteGibbs_log]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,←Finset.sum_mul,h1,one_mul]

theorem finite_gibbs_entropy_identity [Nonempty J] (s : J→ℝ) :
    naturalShannon (finiteGibbs s) = Real.log (finitePartition s) - ∑ j,finiteGibbs s j*s j := by
  unfold naturalShannon
  calc
    _ = ∑ j,(finiteGibbs s j*Real.log (finitePartition s)-finiteGibbs s j*s j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [finiteGibbs_log]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,←Finset.sum_mul,finiteGibbs_sum_one,one_mul]

theorem actual_finite_gibbs_maximizes [Nonempty J] (s p : J→ℝ)
    (hp : ∀ j,0≤p j) (h1 : ∑ j,p j=1)
    (hMean : ∑ j,p j*s j=∑ j,finiteGibbs s j*s j) :
    naturalShannon p≤naturalShannon (finiteGibbs s) := by
  rw [finite_gibbs_entropy_identity,←hMean]
  exact finite_shannon_le_gibbs_dual s p hp h1

#print axioms finiteGibbs_positive
#print axioms finiteGibbs_sum_one
#print axioms finiteGibbs_log
#print axioms finite_shannon_le_gibbs_dual
#print axioms finite_gibbs_entropy_identity
#print axioms actual_finite_gibbs_maximizes
end
end MFS.MatroidEntropyGeneral
