import Testing.ActualMoments
import Clipping.Projection

namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian
open MeasureTheory MeasureTheory.VectorMeasure Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
set_option maxHeartbeats 375000
set_option maxRecDepth 8192

def coord (B : ℝ) (j : Fin d) (v : Signal d) : ℝ := receiverClip B 0 v j

def along (B : ℝ) (e v : Signal d) : ℝ := ⟪e,receiverClip B 0 v⟫

private theorem section_meas (f : Signal d × Signal d → Signal d) (hf : Measurable f)
    (y : Signal d) : Measurable (fun v => f (y,v)) :=
  hf.comp (measurable_prodMk_left (x := y))

theorem clip_meas (B : ℝ) (d : ℕ) : Measurable (fun v : Signal d => receiverClip B 0 v) :=
  section_meas (fun z => receiverClip B z.1 z.2) (measurable_receiverClip B) 0

theorem coord_meas (B : ℝ) (j : Fin d) : Measurable (coord B j) := by
  unfold coord
  have hc := clip_meas B d
  fun_prop

theorem along_meas (B : ℝ) (e : Signal d) : Measurable (along B e) := by
  unfold along
  have hc := clip_meas B d
  fun_prop

theorem coord_bound {B : ℝ} (hB : 0 ≤ B) (j : Fin d) (v : Signal d) : |coord B j v| ≤ B := by
  have h : ‖receiverClip B 0 v‖ ≤ B := by simpa using receiverClip_norm_offset_le hB 0 v
  simpa only [coord,Real.norm_eq_abs] using (PiLp.norm_apply_le _ j).trans h

theorem along_bound {B : ℝ} (hB : 0 ≤ B) {e : Signal d} (he : ‖e‖ = 1) (v : Signal d) :
    |along B e v| ≤ B := by
  have h : ‖receiverClip B 0 v‖ ≤ B := by simpa using receiverClip_norm_offset_le hB 0 v
  exact (abs_real_inner_le_norm _ _).trans (by rw [he,one_mul]; exact h)

def component (a : FiniteQuantumMeasurements d n) (B : ℝ) (z : Signal d) (j : Fin d) :=
  operatorMoment (a.bob.outcome z) (coord B j)

theorem component_hermitian (a : FiniteQuantumMeasurements d n) {B : ℝ} (hB : 0 ≤ B)
    (z : Signal d) (j : Fin d) : (component a B z j).IsHermitian :=
  receiver_moment_hermitian a z _ (coord_meas B j) hB (coord_bound hB j)

theorem moment_bound (a : FiniteQuantumMeasurements d n) (z : Signal d)
    {f : Signal d → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, |f v| ≤ C) :
    operatorMoment (a.bob.outcome z) f * operatorMoment (a.bob.outcome z) f ≼
      C^2 • (1 : QuantumMatrix n) := by
  let μ : VectorMeasure (Signal d) (QuantumCoordinates n) := a.bob.outcome z
  let h (v : Signal d) := Real.sqrt (C^2 - (f v)^2)
  have hm : Measurable h := by unfold h; fun_prop
  have hp (v : Signal d) : 0 ≤ C^2 - (f v)^2 := sub_nonneg.mpr (sq_le_sq.mpr (by
    rw [abs_of_nonneg hC]; exact hb v))
  have hh (v : Signal d) : |h v| ≤ C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff.mpr ⟨hC,sub_le_self _ (sq_nonneg _)⟩)
  have h1 := receiver_moment_hermitian a z _ hm hC hh
  have h2 := receiver_moment_square_le a z _ hm hC hh
  have h3 : (operatorMoment μ h * operatorMoment μ h).PosSemidef := by
    simpa only [μ,h1.eq] using Matrix.posSemidef_conjTranspose_mul_self (operatorMoment μ h)
  refine loewner_trans (receiver_moment_square_le a z _ hf hC hb) ?_
  have hh' : (fun v => h v ^ 2) = fun v => C^2 - (f v)^2 := funext fun v => Real.sq_sqrt (hp v)
  rw [hh'] at h2
  have he : operatorMoment μ (fun v => C^2 - (f v)^2) =
      C^2 • (1 : QuantumMatrix n) - operatorMoment μ (fun v => (f v)^2) := by
    have hh0 (v : Signal d) : |(f v)^2| ≤ C^2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sub_nonneg.mp (hp v)
    have hh1 := operatorMoment_sub_const μ (a.bob_total z) _ (hf.pow_const 2) hh0 (C^2)
    have hh2 : operatorMoment μ (fun v => -((f v)^2 - C^2)) =
        -operatorMoment μ (fun v => (f v)^2 - C^2) := by
      exact VectorMeasure.integral_fun_neg μ _ (fun v => (f v)^2 - C^2)
    rw [hh1, neg_sub] at hh2
    simpa only [neg_sub] using hh2
  have hm' : (operatorMoment μ (fun v => C^2 - (f v)^2)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (h3.nonneg.trans (Matrix.le_iff.mpr h2))
  rwa [he] at hm'

#print axioms moment_bound
end
end Journal.LiftReadout
