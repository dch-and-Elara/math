import Gaussian.Crossing
import Exclusion.Compact

namespace Journal.Gaussian
open Coarse Comparison Filter Exclusion MeasureTheory
open scoped Topology InnerProductSpace

variable {d : ℕ}
set_option maxHeartbeats 600000

theorem tailEffort_exact (t a : ℝ) (s : Transcript d) :
    tailEffort t a s = t * (‖s.2.1‖^2 - 2*⟪s.1.1,s.2.1⟫_ℝ + a*(2-a)*‖s.1.1‖^2) := by
  unfold tailEffort displacement
  rw [norm_sub_sq_real,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm]
  ring

theorem tailEffort_radial {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 2) (s : Transcript d) :
    t * (‖s.2.1‖ * (‖s.2.1‖ - 2*‖s.1.1‖)) ≤ tailEffort t a s := by
  rw [tailEffort_exact]
  apply mul_le_mul_of_nonneg_left _ ht
  have h := (le_abs_self _).trans (abs_real_inner_le_norm s.1.1 s.2.1)
  linarith only [h,mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg ‖s.1.1‖)]

theorem tailEffort_loss {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 2) (s : Transcript d) :
    -(t * ‖s.1.1‖^2) ≤ tailEffort t a s := by
  apply le_trans _ (tailEffort_radial ht ha ha' s)
  linarith only [mul_nonneg ht (sq_nonneg (‖s.2.1‖ - ‖s.1.1‖))]

noncomputable def subcriticalGap (σ ε : ℝ) := min (1/128) ((2 - 1/σ)*ε/16)

theorem subcriticalGap_pos {σ ε : ℝ} (hs : 1/2 < σ) (he : 0 < ε) :
    0 < subcriticalGap σ ε := by
  have hp : 0 < σ := by linarith
  have hh : 0 < 2 - 1/σ := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  unfold subcriticalGap
  positivity

theorem scaled_signal_lower {R L a : ℝ} (hr : 0 < R) (ha : |a| * L ≤ 1/8)
    {s : Transcript d} (hd : s ∈ Coarse.discarded d a (R/4)) (hx : ‖s.1.1‖ ≤ L * R) :
    R/8 ≤ ‖s.2.1‖ := by
  have h := (mem_discarded_iff _ _ _).mp hd
  have h' := norm_sub_le s.2.1 (a • s.1.1)
  rw [norm_smul,Real.norm_eq_abs] at h'
  linarith only [h,h',mul_le_mul_of_nonneg_right ha hr.le,mul_le_mul_of_nonneg_left hx (abs_nonneg a)]

/-- Uniform loss on the part of the subcritical region outside the bad boxes.
No convergence of conditional laws is needed. -/
theorem subcritical_pointwise {σ ε t a R : ℝ} (hsig : 1/2 < σ) (he : 0 < ε) (ht : 0 ≤ t) (hr : 0 < R)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (haL : |a| * (signalRadius σ/2-ε) ≤ 1/8)
    {s : Transcript d} (hd : s ∈ Coarse.discarded d a (R/4))
    (hx : ‖s.1.1‖ ≤ (signalRadius σ/2-ε)*R)
    (hgood : scaledPair R (senderMark s) ∉ subcriticalPairs d σ (1/32) ε) :
    subcriticalGap σ ε * t * R^2 ≤ tailEffort t a s := by
  have hu := scaled_signal_lower hr haL hd hx
  have hslack : 8 * subcriticalGap σ ε * R ≤ ‖s.2.1‖ - 2*‖s.1.1‖ := by
    by_cases hs : R/32 ≤ ‖s.1.1‖
    · have h : 2*‖s.1.1‖+(2-1/σ)*ε/2*R < ‖s.2.1‖ := by
        by_contra! hb
        apply hgood
        simp only [subcriticalPairs,Set.mem_ofPred_eq,scaledPair,senderMark,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul,le_div_iff₀ hr,div_le_iff₀ hr]
        refine ⟨by linarith, hx, by linarith,?_⟩
        have hσ : 0 < σ := by linarith
        field_simp at hb ⊢
        linarith only [hb]
      have hh : subcriticalGap σ ε ≤ (2-1/σ)*ε/16 := min_le_right _ _
      linarith only [h,mul_le_mul_of_nonneg_right hh hr.le]
    · have hh : subcriticalGap σ ε ≤ 1/128 := min_le_left _ _
      linarith only [hs,hu,mul_le_mul_of_nonneg_right hh hr.le]
  apply le_trans _ (tailEffort_radial ht ha ha' _)
  have hg := subcriticalGap_pos hsig he
  have hb := mul_le_mul hu hslack (by positivity) (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hb ht]

#print axioms subcritical_pointwise
end Journal.Gaussian
