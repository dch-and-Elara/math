import Testing.Measurements

namespace Journal.Testing

open Journal.Gaussian MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The static transcript measure before multiplication by the Gaussian
likelihood. -/
noncomputable def staticLaw (σ : ℝ) (p : NonSignalingPolicy d) : Measure (Transcript d) :=
  ((sourceLaw d σ).prod volume).compProd p.joint

noncomputable def trackingLoss (s : Transcript d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)

theorem trackingLoss_measurable : Measurable (trackingLoss (d := d)) := by
  unfold trackingLoss
  fun_prop

/-- A likelihood lower bound on a retained transcript region turns a physical
tracking budget into a static tracking budget on that same region. -/
theorem static_tracking_le_physical {σ : ℝ} (p : NonSignalingPolicy d)
    {W : Set (Transcript d)} (hW : MeasurableSet W) {l : ℝ≥0∞}
    (hl : ∀ z ∈ W, l ≤ noiseLikelihood (z.1.2 - z.2.1)) :
    l * (∫⁻ z in W, trackingLoss z ∂staticLaw σ p) ≤
      ∫⁻ z in W, trackingLoss z ∂actualLaw σ p := by
  let L : Transcript d → ℝ≥0∞ := fun z => noiseLikelihood (z.1.2 - z.2.1)
  have hL : Measurable L := (noiseLikelihood_measurable d).comp (by fun_prop)
  change l * (∫⁻ z in W, trackingLoss z ∂staticLaw σ p) ≤
    ∫⁻ z, trackingLoss z ∂((staticLaw σ p).withDensity L).restrict W
  rw [restrict_withDensity hW, lintegral_withDensity_eq_lintegral_mul _ hL
    trackingLoss_measurable, ← lintegral_const_mul _ trackingLoss_measurable]
  apply lintegral_mono_ae
  rw [ae_restrict_iff' hW]
  exact ae_of_all _ fun z hz => mul_le_mul' (hl z hz) le_rfl

/-- The averaging step used for a sector ball or a midpoint ball. The strict
margin is the available integral budget divided by the mass of the ball. -/
theorem exists_observation_of_tracking_budget {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {W : Set Y} (hW : MeasurableSet W) (cost : Y → ℝ≥0∞) {b : ℝ≥0∞}
    (hbudget : (∫⁻ y in W, cost y ∂μ) < b * μ W) :
    ∃ y ∈ W, cost y ≤ b := by
  by_contra! h
  have h' : b * μ W ≤ ∫⁻ y in W, cost y ∂μ := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    rw [ae_restrict_iff' hW]
    exact ae_of_all _ fun y hy => le_of_lt (h y hy)
  exact (not_lt_of_ge h') hbudget

#print axioms static_tracking_le_physical

end Journal.Testing
