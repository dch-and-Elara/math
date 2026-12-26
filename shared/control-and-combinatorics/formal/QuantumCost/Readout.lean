import QuantumCost.Reduction
import ReadoutSum.Window

namespace Journal.QuantumCost
open Journal.Gaussian Journal.ReadoutSum Journal.LiftReadout Journal.FineWindows
open Journal.FineLoss MeasureTheory
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

/-- The estimate used by the weighted converse holds for the Born kernel of
each actual policy. No auxiliary joint measurement is imposed. -/
theorem paid_readout : ReadoutEstimate := by
  intro d n s ρ σ η ε t ζ κ B b ξ e F p ht ht₁ hm hB hc hw
  have hR := (Journal.Localization.observationScale_parameters ht ht₁).1
  refine ⟨fun i => cellIntegrand_integrableOn p F κ i (cellWindow F e i) (hc i),
    fun i => cellIntegrand_nonneg p F κ i (hc i), ?_⟩
  exact shifted_readout_sum_le_tracking p F κ ht ht₁ hm (cellWindow F e) (ξ := ξ)
    hR.le hB hc (cellWindow_measurable F e)
    (fun i y hy => by rw [dist_eq_norm]; exact hw.shifted_norm_le i y hy)
    (fun i => hw.shifted_mass_le i _ (hw.window_measurable i) Set.Subset.rfl)

#print axioms paid_readout
end Journal.QuantumCost
