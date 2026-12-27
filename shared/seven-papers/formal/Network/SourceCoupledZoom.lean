import Network.SourceZoom
import Network.SourceCoupling

namespace Network.Source
open Filter MeasureTheory
open scoped ENNReal _root_.Topology

variable {s n : ℕ} (G : Topology s n)
variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A common-scale zoom in each coordinate can be followed by a coupling.
    The chosen widths and all local gains are those of the original sequence. -/
theorem coupled_zoom_region {νj : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (νj j)]
    {r δ : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hδ : ∀ j, 0 ≤ δ j) (hlim : Tendsto δ atTop (𝓝 0))
    (hsel : ∀ j, Selects μ (νj j) (fun z x => z+r j*x))
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hx : ∀ j, MeasurePreserving (X j) π (νj j))
    (hy : MeasurePreserving Y π ν) (hc : ∀ j ω, dist (X j ω) (Y ω) ≤ δ j) :
    RobustRegion G μ ⊆ RobustRegion G ν := by
  apply closure_mono
  rintro u ⟨d,b,N,L,f,hN,hNt,hL,hE,hRate⟩
  let ε (j : ℕ) := ENNReal.ofReal (1/((j:ℝ)+1))
  have hε (j) : 0 < ε j := ENNReal.ofReal_pos.mpr (by positivity)
  have hsmall (j : ℕ) : ∃ k ≥ j, ENNReal.ofReal ((r j)⁻¹ ^ 2)*normalizedMSE G μ (f k) < ε j := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((r j)⁻¹ ^ 2)) hE
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    exact ((eventually_ge_atTop j).and (h.eventually (gt_mem_nhds (hε j)))).exists
  choose k hk hkE using hsmall
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  choose F hFL hFE using fun j => zoom_finite G (hr j) (hsel j) (hL (k j))
  have hbound (j : ℕ) : normalizedMSE G ν (F j) ≤ 2*ε j +
      2*(Fintype.card (DemandGate G) : ℝ≥0∞)*ENNReal.ofReal ((errorGain G L*δ j)^2) :=
    (coupled_mse G (hx j) hy (hFL j) (hδ j) (hc j)).trans
      (add_le_add_left (mul_le_mul_right ((hFE j).trans (hkE j).le) _) _)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0))
  have ht : Tendsto (fun j => ENNReal.ofReal ((errorGain G L*δ j)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]
      using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim.const_mul (errorGain G L)).pow 2)
  have hb := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)*(Fintype.card (DemandGate G) : ℝ≥0∞)) ht
    (Or.inr (by finiteness))
  have hb' := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) hεlim (Or.inr (by norm_num))
  have hh := hb'.add hb
  simp only [mul_zero,add_zero] at hh
  exact ⟨d ∘ k,b ∘ k,N ∘ k,L,F,fun j => hN (k j),hNt.comp hkt,hFL,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) hbound,
    hRate.comp hkt⟩

#print axioms Network.Source.coupled_zoom_region
end Network.Source
