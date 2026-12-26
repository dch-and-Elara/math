import Gaussian.Assignment
import Gaussian.Plateau
import Gaussian.WeightedMoment

namespace Journal.Gaussian
open Filter Threshold MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {σ : ℝ}

noncomputable def zeroGain (v x : Signal d) : ℝ := ‖x‖^2 - ‖v - x‖^2

theorem zeroGain_integrable (σ : ℝ) (v : Signal d) :
    Integrable (zeroGain v) (sourceLaw d σ) := by
  have := sourceLaw_isGaussian d σ
  have h : MemLp (fun x : Signal d => v - x) 2 (sourceLaw d σ) :=
    (memLp_const v).sub IsGaussian.memLp_two_id
  exact (source_square_integrable d σ).sub (h.integrable_norm_pow (by decide))

theorem zeroGain_bound (v x : Signal d) : ‖zeroGain v x‖ ≤ 2 * ‖v‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [zeroGain, Real.norm_eq_abs, abs_le]
  constructor
  · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v x) 2
    nlinarith [sq_nonneg (‖v‖ - ‖x‖)]
  · nlinarith [sq_nonneg ‖v - x‖, sq_nonneg ‖v‖]

/-- Removing any small piece whose scaled mass vanishes costs a negligible
amount in effort. No independence of that piece from the source is assumed. -/
theorem trim_zeroGain (A : ℝ → Set (Signal d)) {e : Signal d} (he : ‖e‖ = 1) (z : ℝ)
    (ha : Tendsto (fun R => R ^ 2 * ((sourceLaw d σ).real (A R) / sourceMass σ R))
      atTop (𝓝 0)) :
    Tendsto (fun R => (∫ x in A R, zeroGain (height σ R z • e) x ∂sourceLaw d σ) /
      sourceMass σ R) atTop (𝓝 0) := by
  have hz := ((((plateau_height_limit σ z).pow 2).const_mul 2).mul ha).add
    (negligible_source_moment A ha)
  rw [mul_zero,add_zero] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hz
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  let v := height σ R z • e
  have h := sourceMass_pos σ hR
  have hv : ‖v‖ ^ 2 = height σ R z ^ 2 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  have hb : ‖∫ x in A R, zeroGain v x ∂sourceLaw d σ‖ ≤
      (sourceLaw d σ).real (A R) * (2 * ‖v‖ ^ 2) +
        (∫ x in A R, ‖x‖ ^ 2 ∂sourceLaw d σ) := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_add (integrable_const _)
      (source_square_integrable d σ).restrict]
    exact integral_mono (zeroGain_integrable σ v).norm.restrict
      ((integrable_const _).add (source_square_integrable d σ).restrict) (zeroGain_bound v)
  rw [hv] at hb
  rw [norm_div, Real.norm_eq_abs (sourceMass σ R), abs_of_pos h]
  refine (div_le_div_of_nonneg_right hb h.le).trans_eq ?_
  field_simp

variable {ι : Type} [Fintype ι] [LinearOrder ι] (e : ι → Signal d) (m : ι → ℝ)

theorem assigned_zeroGain_limit (hs : 1/2 < σ) (he : ∀ i, ‖e i‖ = 1) (hi : Function.Injective e)
    (i : ι) (hm : 0 < m i) (z : ℝ) :
    Tendsto (fun R => (∫ x in assigned e σ m R i,
      zeroGain (height σ R z • e i) x ∂sourceLaw d σ) / sourceMass σ R) atTop
      (𝓝 (signalRadius σ * m i * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m i)) - z))) := by
  have hz := (plateauPotential_limit hs hm (he i) z).sub
    (trim_zeroGain (fun R => discarded e σ m R i) (he i) z (discarded_scaled_zero e m hs he hi i))
  rw [sub_zero] at hz
  apply hz.congr
  intro R
  rw [assigned, setIntegral_sdiff (discarded_measurable e m σ R i)
    (zeroGain_integrable _ _).integrableOn (discarded_subset e m σ R i), sub_div]
  rfl

#print axioms assigned_zeroGain_limit
end Journal.Gaussian

