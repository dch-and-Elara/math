
import Gaussian.GainComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Journal.Gaussian

open Filter
open scoped Topology

/-- One can remove an auxiliary slack after the cheap-control limit. The
slack may enter the bound and the proof of its eventual validity. -/
theorem gainUpper_of_tendsto_upper_bounds {A : Type*} {L : Filter ℝ} {D : Filter A}
    [NeBot D] {gain : ℝ → ℝ} {bound : A → ℝ} {limit : ℝ}
    (hbound : ∀ᶠ δ in D, GainUpper L gain (bound δ))
    (hδ : Tendsto bound D (𝓝 limit)) :
    GainUpper L gain limit := by
  intro k hk
  obtain ⟨δ, hu, hlt⟩ := (hbound.and ((tendsto_order.mp hδ).2 k hk)).exists
  exact hu k hlt

/-- The two factors in r2 §5.4 are (1−Δ₀)⁻¹ for averaging and
(1−Δ₀)^(−1/η) for the scalar penalty rescaling, where η=θC−(1−θ). -/
noncomputable def quantumAveragingFactor (η Δ : ℝ) : ℝ :=
  Real.exp ((-1 - 1 / η) * Real.log (1 - Δ))

theorem quantumAveragingFactor_tendsto (η : ℝ) :
    Tendsto (quantumAveragingFactor η) cheapLimit (𝓝 1) := by
  have h : ContinuousAt (quantumAveragingFactor η) 0 := by
    unfold quantumAveragingFactor
    fun_prop (disch := norm_num)
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds : cheapLimit ≤ 𝓝 0)
  have hzero : quantumAveragingFactor η 0 = 1 := by simp [quantumAveragingFactor]
  rw [hzero] at ht
  exact ht

/-- This is the final order of limits in the unrestricted quantum upper bound.
For each fixed small core loss, the input is the bound after the tariff limit. -/
theorem quantum_upper_remove_core_loss
    {gain : ℝ → ℝ} {η U : ℝ}
    (hfixed : ∀ᶠ Δ in cheapLimit,
      GainUpper cheapLimit gain (quantumAveragingFactor η Δ * U)) :
    GainUpper cheapLimit gain U := by
  have : NeBot cheapLimit := by unfold cheapLimit; infer_instance
  apply gainUpper_of_tendsto_upper_bounds hfixed
  simpa using (quantumAveragingFactor_tendsto η).mul_const U

#print axioms gainUpper_of_tendsto_upper_bounds
#print axioms quantum_upper_remove_core_loss

end Journal.Gaussian
