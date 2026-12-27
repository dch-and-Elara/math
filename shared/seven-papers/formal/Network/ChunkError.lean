import Network.ChunkLift
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace Network

open MeasureTheory Filter
open scoped ENNReal _root_.Topology

variable {s n : ℕ} {a d : Fin s → ℕ} {b c : Fin n → ℕ} {G : Topology s n}
    {f : Discrete G d b 2 2} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : Set ℝ} {T : SeparatedPartitions K} {m M : ℕ} {ε R : ℝ}

theorem normalizedSquareError_bound (F : Analog G a c) (x : Source a) {D : ℝ}
    (h : ∀ v : DemandGate G, ∀ k, dist (run G F x v k)
      (wanted G (demandGroup_spec G v) x k) ≤ D) :
    normalizedSquareError G F x ≤ (Fintype.card (DemandGate G) : ℝ≥0∞) * ENNReal.ofReal (D^2) := by
  let N := ∑ i, a i
  let E := ENNReal.ofReal (D^2)
  have hgate (v : DemandGate G) :
      (∑ k, ENNReal.ofReal ((run G F x v k - wanted G (demandGroup_spec G v) x k)^2)) ≤
        (N : ℝ≥0∞) * E := by
    have hn : outputDim G a c v ≤ N := by
      simp only [outputDim, demandGroup_spec G v, Option.elim_some]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    calc
      _ ≤ ∑ _k : Fin (outputDim G a c v), E := by
        apply Finset.sum_le_sum
        intro k _
        apply ENNReal.ofReal_le_ofReal
        have hh := pow_le_pow_left₀ dist_nonneg (h v k) 2
        rwa [Real.dist_eq, sq_abs] at hh
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hn) _
  unfold normalizedSquareError
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _v : DemandGate G, E := by
      apply Finset.sum_le_sum
      intro v _
      refine (mul_le_mul_right (hgate v) (N : ℝ≥0∞)⁻¹).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

noncomputable def scheduleBound (G : Topology s n) (T : SeparatedPartitions K)
    (m J : ℕ) (R ε : ℝ) : ℝ≥0∞ :=
  (Fintype.card (DemandGate G) : ℝ≥0∞) * ENNReal.ofReal ((T.diameter * (T.lambda^m)^J)^2) +
  (Fintype.card (DemandGate G) : ℝ≥0∞) * ENNReal.ofReal ((2*R)^2) *
    ENNReal.ofReal ((J+1 : ℕ) * ε)

/-- Finite horizon, uniform local gain, simultaneous block error. The two terms
    account for the final cell diameter and rejected tuples, respectively. -/
theorem schedule_mse (S : ChunkSchedule G f T μ a m ε) (J : ℕ) (hK : IsCompact K)
    (hμ : μ Kᶜ = 0) (hR : 0 ≤ R) (hr : ∀ x ∈ K, |x| ≤ R)
    (hρ₁ : T.lambda^m < 1) (hM : (M / (1 - T.lambda^m) : ℝ) * T.lambda^m ≤ 1/2)
    (hw : ∀ v, G.demand v = none → 2^b v ≤ M^c v) :
    ∃ F : Analog G a c, Gains G (fun _ => streamGain T m M R) F ∧
      normalizedMSE G μ F ≤ scheduleBound G T m J R ε := by
  obtain ⟨F,hF,hok,hclip⟩ := lift_schedule S J hR hr hρ₁ hM hw
  let good := (Fintype.card (DemandGate G) : ℝ≥0∞) *
    ENNReal.ofReal ((T.diameter * (T.lambda^m)^J)^2)
  let bad := (Fintype.card (DemandGate G) : ℝ≥0∞) * ENNReal.ofReal ((2*R)^2)
  refine ⟨F,hF,?_⟩
  calc
    _ ≤ ∫⁻ x, good + (S.rejected J).indicator (fun _ => bad) x ∂iidSource μ a := by
      apply lintegral_mono_ae
      filter_upwards [ae_supported_iid (d := a) hK.measurableSet hμ] with x hx
      by_cases h : x ∈ S.rejected J
      · rw [Set.indicator_of_mem h]
        refine le_trans (normalizedSquareError_bound F x (D := 2*R) ?_) (le_add_self)
        intro v k
        rw [Real.dist_eq, two_mul]
        exact (abs_sub _ _).trans (add_le_add (hclip x v k) (hr _ (hx _ _)))
      · exact (normalizedSquareError_bound F x (hok x ⟨hx,h⟩)).trans le_self_add
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator (S.measurable_rejected J), setLIntegral_const]
      have hh := ENNReal.ofReal_le_ofReal (S.rejection_bound J)
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
      exact add_le_add le_rfl (mul_le_mul_right hh _)

theorem scheduleBound_tendsto (G : Topology s n) (T : SeparatedPartitions K)
    (m : ℕ) (hρ₁ : T.lambda^m < 1) (R : ℝ) (e : ℕ → ℝ)
    (he : Tendsto (fun j : ℕ => ((j+1 : ℕ) : ℝ)*e j) atTop (𝓝 0)) :
    Tendsto (fun j => scheduleBound G T m j R (e j)) atTop (𝓝 0) := by
  let D := (Fintype.card (DemandGate G) : ℝ≥0∞)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg T.lambda_pos.le m) hρ₁
  have hgood := ENNReal.Tendsto.const_mul (a := D)
    (ENNReal.tendsto_ofReal ((hp.const_mul T.diameter).pow 2)) (Or.inr (by simp [D]))
  have hbad := ENNReal.Tendsto.const_mul (a := D * ENNReal.ofReal ((2*R)^2))
    (ENNReal.tendsto_ofReal he) (Or.inr (by unfold D; finiteness))
  simpa [scheduleBound, D] using hgood.add hbad

#print axioms Network.normalizedSquareError_bound
#print axioms Network.schedule_mse
#print axioms Network.scheduleBound_tendsto

end Network
