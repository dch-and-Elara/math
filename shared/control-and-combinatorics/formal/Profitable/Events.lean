import Gaussian.EffortLower

namespace Journal.Profitable

open Gaussian Coarse Comparison MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The unweighted gain in sender effort relative to sending zero. -/
def effortPotential (m : SenderMark d) : ℝ := 2 * ⟪m.1, m.2⟫ - ‖m.2‖ ^ 2

theorem effortPotential_measurable (d : ℕ) : Measurable (effortPotential (d := d)) := by
  unfold effortPotential
  fun_prop

theorem positive_effort_norms {m : SenderMark d} (hm : 0 < effortPotential m) :
    0 < ‖m.2‖ ∧ ‖m.2‖ < 2 * ‖m.1‖ := by
  have hu : 0 < ‖m.2‖ := by
    by_contra! h
    have he : m.2 = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simp [effortPotential, he] at hm
  refine ⟨hu, (mul_lt_mul_iff_right₀ hu).mp ?_⟩
  change 0 < 2 * ⟪m.1, m.2⟫ - ‖m.2‖ ^ 2 at hm
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm m.1 m.2)
  nlinarith only [hm, hc]

/-- The profitable part of the discarded sender marks, before the geometric cut. -/
def profitableMark (d : ℕ) (σ η t : ℝ) : Set (SenderMark d) :=
  discardedMark d (affineSlope σ t) (observationScale t / 4) ∩
    ({m | η * observationScale t ≤ ‖m.1‖} ∩ {m | 0 < effortPotential m})

/-- Sender region shared by the classical and quantum grouping arguments. -/
def retainedMark (d : ℕ) (σ η ε t : ℝ) : Set (SenderMark d) :=
  profitableMark d σ η t ∩
    ({m | (signalRadius σ / 2 - ε) * observationScale t ≤ ‖m.1‖} ∩
      ({m | ‖m.1‖ ≤ (signalRadius σ / 2 + ε) * observationScale t} ∩
        {m | (signalRadius σ - 3 * ε) * observationScale t ≤ ‖m.2‖}))

def profitableEvent (d : ℕ) (σ η t : ℝ) : Set (Transcript d) :=
  senderMark ⁻¹' profitableMark d σ η t

def retainedEvent (d : ℕ) (σ η ε t : ℝ) : Set (Transcript d) :=
  senderMark ⁻¹' retainedMark d σ η ε t

def exceptionalEvent (d : ℕ) (σ η ε t : ℝ) : Set (Transcript d) :=
  profitableEvent d σ η t \ retainedEvent d σ η ε t

theorem profitableMark_measurable (d : ℕ) (σ η t : ℝ) :
    MeasurableSet (profitableMark d σ η t) :=
  (measurableSet_discardedMark _ _).inter
    ((measurableSet_le measurable_const measurable_fst.norm).inter
      (measurableSet_lt measurable_const (effortPotential_measurable d)))

theorem retainedMark_measurable (d : ℕ) (σ η ε t : ℝ) :
    MeasurableSet (retainedMark d σ η ε t) :=
  (profitableMark_measurable d σ η t).inter
    ((measurableSet_le measurable_const measurable_fst.norm).inter
      ((measurableSet_le measurable_fst.norm measurable_const).inter
        (measurableSet_le measurable_const measurable_snd.norm)))

theorem profitableEvent_measurable (d : ℕ) (σ η t : ℝ) :
    MeasurableSet (profitableEvent d σ η t) :=
  (profitableMark_measurable d σ η t).preimage measurable_senderMark

theorem retainedEvent_measurable (d : ℕ) (σ η ε t : ℝ) :
    MeasurableSet (retainedEvent d σ η ε t) :=
  (retainedMark_measurable d σ η ε t).preimage measurable_senderMark

theorem exceptionalEvent_measurable (d : ℕ) (σ η ε t : ℝ) :
    MeasurableSet (exceptionalEvent d σ η ε t) :=
  (profitableEvent_measurable d σ η t).diff (retainedEvent_measurable d σ η ε t)

theorem mem_profitableEvent {σ η t : ℝ} {s : Transcript d} :
    s ∈ profitableEvent d σ η t ↔
      s ∈ discarded d (affineSlope σ t) (observationScale t / 4) ∧
        η * observationScale t ≤ ‖s.1.1‖ ∧ 0 < effortPotential (senderMark s) := by
  rw [discarded_eq_preimage]
  rfl

theorem mem_retainedEvent {σ η ε t : ℝ} {s : Transcript d} :
    s ∈ retainedEvent d σ η ε t ↔
      s ∈ profitableEvent d σ η t ∧
      (signalRadius σ / 2 - ε) * observationScale t ≤ ‖s.1.1‖ ∧
      ‖s.1.1‖ ≤ (signalRadius σ / 2 + ε) * observationScale t ∧
      (signalRadius σ - 3 * ε) * observationScale t ≤ ‖s.2.1‖ :=
  Iff.rfl

theorem mem_exceptionalEvent {σ η ε t : ℝ} {s : Transcript d} :
    s ∈ exceptionalEvent d σ η ε t ↔
      s ∈ profitableEvent d σ η t ∧
      (‖s.1.1‖ < (signalRadius σ / 2 - ε) * observationScale t ∨
        (signalRadius σ / 2 + ε) * observationScale t < ‖s.1.1‖ ∨
        ‖s.2.1‖ < (signalRadius σ - 3 * ε) * observationScale t) := by
  rw [exceptionalEvent, mem_sdiff, mem_retainedEvent]
  simp only [not_and_or, not_le]
  tauto

/-- The retained sender marks also have the angular control used by both
grouping arguments. -/
theorem retainedEvent_scaled_geometry {σ η ε t : ℝ} {s : Transcript d}
    (hR : 0 < observationScale t) (hs : s ∈ retainedEvent d σ η ε t) :
    signalRadius σ / 2 - ε ≤ ‖s.1.1‖ / observationScale t ∧
    ‖s.1.1‖ / observationScale t ≤ signalRadius σ / 2 + ε ∧
    signalRadius σ - 3 * ε ≤ ‖s.2.1‖ / observationScale t ∧
    ‖s.2.1‖ / observationScale t < signalRadius σ + 2 * ε ∧
    signalRadius σ / 2 - 3 * ε / 2 <
      ⟪s.1.1, s.2.1⟫ / (observationScale t * ‖s.2.1‖) ∧
    ⟪s.1.1, s.2.1⟫ / (observationScale t * ‖s.2.1‖) ≤ signalRadius σ / 2 + ε := by
  obtain ⟨hp, hx₀, hx₁, hu₀⟩ := mem_retainedEvent.mp hs
  have hpos := (mem_profitableEvent.mp hp).2.2
  obtain ⟨hu, hux⟩ := positive_effort_norms hpos
  change 0 < ‖s.2.1‖ at hu
  change ‖s.2.1‖ < 2 * ‖s.1.1‖ at hux
  have hu₁ : ‖s.2.1‖ < (signalRadius σ + 2 * ε) * observationScale t := by linarith
  refine ⟨(le_div_iff₀ hR).mpr hx₀, (div_le_iff₀ hR).mpr hx₁, (le_div_iff₀ hR).mpr hu₀,
    (div_lt_iff₀ hR).mpr hu₁, ?_, ?_⟩
  · apply (lt_div_iff₀ (mul_pos hR hu)).mpr
    have hbound := mul_le_mul_of_nonneg_right hu₀ (norm_nonneg s.2.1)
    change 0 < 2 * ⟪s.1.1, s.2.1⟫ - ‖s.2.1‖ ^ 2 at hpos
    nlinarith only [hbound, hpos]
  · apply (div_le_iff₀ (mul_pos hR hu)).mpr
    have hbound := mul_le_mul_of_nonneg_right hx₁ (norm_nonneg s.2.1)
    exact ((le_abs_self _).trans (abs_real_inner_le_norm s.1.1 s.2.1)).trans (by
      simpa only [mul_assoc] using hbound)

end

end Journal.Profitable
