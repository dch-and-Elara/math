import Network.SourceDyadicLaw

namespace Network.Cantor
open Filter MeasureTheory
open scoped _root_.Topology ENNReal

/-- A single sequence with fixed local gains and variable homogeneous Cantor
    laws converging to the dyadic law is a robust uniform-source sequence. -/
theorem uniform_limit {s n : ℕ} (G : Topology s n)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr' : ∀ j, r j < 1/2) (hR : Tendsto r atTop (𝓝 (1/2)))
    {d : ℕ → Fin s → ℕ} {b : ℕ → Fin n → ℕ} {N : ℕ → ℝ} {L : Fin n → NNReal}
    {f : ∀ j, Analog G (d j) (b j)} (hL : ∀ j, Gains G L (f j))
    (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop) {u : Rate G}
    (hu : Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u))
    (he : Tendsto (fun j => normalizedMSE G (fairLaw (r j)) (f j)) atTop (𝓝 0)) :
    u ∈ RobustLimits G (Source.intervalUniform 0 1) := by
  rw [← dyadic_eq_interval]
  refine ⟨d,b,N,L,f,hN,hNt,hL,?_,hu⟩
  have hδ : Tendsto (fun j => 2*(1/2-r j)) atTop (𝓝 0) := by
    have h := (hR.const_sub (1/2:ℝ)).const_mul 2
    rwa [sub_self,mul_zero] at h
  have hb : Tendsto (fun j => ENNReal.ofReal ((Source.errorGain G L*(2*(1/2-r j)))^2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hδ.const_mul (Source.errorGain G L)).pow 2)
  have hp := ENNReal.Tendsto.const_mul (a := 2*(Fintype.card (DemandGate G) : ℝ≥0∞)) hb
    (Or.inr (by finiteness))
  have hq := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) he (Or.inr (by norm_num))
  have hh := hq.add hp
  simp only [mul_zero,add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    (fun j => dyadic_mse G (hr j) (hr' j) (hL j))

#print axioms Network.Cantor.uniform_limit
end Network.Cantor
