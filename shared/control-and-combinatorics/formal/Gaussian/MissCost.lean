import Gaussian.ReceiverMiss
import Gaussian.NoiseLaw

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped Topology ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

noncomputable def readout (σ m z t : ℝ) :=
  plateauReceiver (betaSlope σ t) (fun _ => height σ (observationScale t) z)
    (assignedMass σ m t) (outputDensity σ t) (outputDensity_meas σ t)

private theorem ratio_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Signal 4) :
    ‖(a/(a+b)) • x‖ ≤ ‖x‖ := by
  have h : 0 ≤ a+b := by linarith
  have hle : a/(a+b) ≤ 1 := by
    rcases h.eq_or_lt with h'|h'
    · rw [← h', div_zero]; norm_num
    · exact (div_le_iff₀ h').mpr (by linarith)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha h)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

theorem readout_norm (σ m z t : ℝ) (u : Outcome) (y : Signal 4) :
    ‖(readout σ m z t).action u y‖ ≤ ‖y‖ + |height σ (observationScale t) z| := by
  have hβ : ‖betaSlope σ t • y‖ ≤ ‖y‖ := by
    unfold betaSlope
    rw [add_comm 1]
    exact ratio_norm (by positivity) zero_le_one _
  cases u with
  | none => exact hβ.trans (le_add_of_nonneg_right (abs_nonneg _))
  | some i =>
    let c := plateauCenters σ z (observationScale t) i
    let A := Cell.receiverWeight * outputDensity σ t y
    let B := Cell.activationWeight * assignedMass σ m t i * (noiseLikelihood (y-c)).toReal
    have ha : 0 ≤ A := mul_nonneg Cell.receiverWeight_pos.le (outputDensity_nonneg _ _ _)
    have hb : 0 ≤ B := mul_nonneg (mul_nonneg Cell.activationWeight_pos.le measureReal_nonneg)
      ENNReal.toReal_nonneg
    change ‖(A/(A+B)) • (betaSlope σ t • y) + (B/(A+B)) • c‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ((ratio_norm ha hb _).trans hβ) ?_)
    rw [add_comm A]
    apply (ratio_norm hb ha c).trans_eq
    unfold c
    rw [plateauCenters,norm_smul,Real.norm_eq_abs,signalDirection_unit,mul_one]

noncomputable def missBound (H : ℝ) (n : Signal 4) : ℝ := 18 * H^2 + 2 * ‖n‖^2

theorem readout_square (σ m z t : ℝ) (i : Label) (u : Outcome) (n : Signal 4) :
    let c := plateauCenters σ z (observationScale t) i
    ‖c - (readout σ m z t).action u (c + n)‖^2 ≤ missBound (height σ (observationScale t) z) n := by
  intro c
  let h := height σ (observationScale t) z
  have hnorm : ‖c‖ = |h| := by
    unfold c plateauCenters
    rw [norm_smul,Real.norm_eq_abs,signalDirection_unit,mul_one]
  have hh : ‖c - (readout σ m z t).action u (c+n)‖ ≤ 3*|h| + ‖n‖ := by
    have hm : ‖(readout σ m z t).action u (c+n)‖ ≤ ‖c+n‖ + |h| := readout_norm .. 
    exact (norm_sub_le _ _).trans (by linarith [norm_add_le c n])
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  change _ ≤ 18 * h^2 + 2 * ‖n‖^2
  nlinarith only [sq_nonneg (3*|h| - ‖n‖), sq_abs h]

theorem missBound_integrable (H : ℝ) :
    Integrable (missBound H) (sourceLaw 4 1) :=
  (integrable_const _).add ((source_square_integrable 4 1).const_mul _)

theorem missBound_limit {σ r : ℝ} (hs : 1/2 < σ) (hc : Cell.SteeringCertificate (signalRadius σ))
    (hr : 1 < r) (z : ℝ) (i : Label) :
    Tendsto (fun R =>
      (∫ n in missEvent σ z r R i, missBound (height σ R z) n ∂sourceLaw 4 1) / tariff R)
      atTop (𝓝 0) := by
  have h := missEvent_small hs hc hr z i
  have hsum := ((((plateau_height_limit σ z).pow 2).const_mul 18).mul h).add
    ((negligible_noise_moment _ h).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold missBound
  rw [integral_add (integrable_const _) ((source_square_integrable 4 1).restrict.const_mul _),
    setIntegral_const,smul_eq_mul,integral_const_mul]
  have ht : 0 < tariff R := Real.exp_pos _
  field_simp
  <;> ring

#print axioms readout_square
#print axioms missBound_limit
end Journal.Receiver

