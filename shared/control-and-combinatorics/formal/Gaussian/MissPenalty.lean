import Gaussian.MissCost

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096

noncomputable def missIntegral (σ z r R : ℝ) (i : Label) : ℝ≥0∞ :=
  ∫⁻ y, noiseLikelihood (y - plateauCenters σ z R i) *
    (missEvent σ z r R i).indicator (fun n => ENNReal.ofReal (missBound (height σ R z) n))
      (y - plateauCenters σ z R i)

theorem missIntegral_eq (σ z r R : ℝ) (i : Label) :
    missIntegral σ z r R i =
      ENNReal.ofReal (∫ n in missEvent σ z r R i, missBound (height σ R z) n ∂sourceLaw 4 1) := by
  let A := missEvent σ z r R i
  let f := fun n => ENNReal.ofReal (missBound (height σ R z) n)
  have hm := missEvent_measurable σ z r R i
  have hf : Measurable f := by unfold f missBound; fun_prop
  have h := lintegral_sub_right_eq_self (μ := volume)
    (fun n => noiseLikelihood n * A.indicator f n) (plateauCenters σ z R i)
  unfold missIntegral
  rw [h, ← physical_noise_test (hf.indicator hm),lintegral_indicator hm,
    ofReal_integral_eq_lintegral_ofReal (missBound_integrable _).restrict
      (ae_of_all _ (fun _ => by unfold missBound; positivity))]

theorem missIntegral_finite (σ z r R : ℝ) (i : Label) : missIntegral σ z r R i ≠ ⊤ := by
  rw [missIntegral_eq]
  exact ENNReal.ofReal_ne_top

noncomputable def missPenalty (σ m z r t : ℝ) : ℝ≥0∞ :=
  ∑ i : Label, ENNReal.ofReal (assignedMass σ m t i) * ENNReal.ofReal Cell.activationWeight *
    missIntegral σ z r (observationScale t) i

theorem missPenalty_finite (σ m z r t : ℝ) : missPenalty σ m z r t ≠ ⊤ := by
  unfold missPenalty
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (missIntegral_finite _ _ _ _ _)

theorem missPenalty_limit {σ m r : ℝ} (hs : 1/2 < σ)
    (hc : Cell.SteeringCertificate (signalRadius σ)) (hr : 1 < r) (hm : 0 < m) (z : ℝ) :
    Tendsto (fun t => (missPenalty σ m z r t).toReal / (t * rareMassScale σ t)) cheapLimit
      (𝓝 0) := by
  let F := fun t (i : Label) => (ENNReal.ofReal (assignedMass σ m t i) *
    ENNReal.ofReal Cell.activationWeight * missIntegral σ z r (observationScale t) i).toReal /
      (t * rareMassScale σ t)
  have h (i : Label) (_ : i ∈ Finset.univ) : Tendsto (fun t => F t i) cheapLimit (𝓝 0) := by
    have h1 := (assignedMass_limit hs hm i).mul_const Cell.activationWeight
    have h2 := (missBound_limit hs hc hr z i).comp observationScale_tendsto
    have hh := h1.mul h2
    rw [mul_zero] at hh
    apply hh.congr'
    apply eventually_cheapLimit_iff.mpr
    refine ⟨1,zero_lt_one,?_⟩
    intro t ht ht1
    have ha : 0 ≤ assignedMass σ m t i := measureReal_nonneg
    have hp : 0 ≤ ∫ n in missEvent σ z r (observationScale t) i,
        missBound (height σ (observationScale t) z) n ∂sourceLaw 4 1 :=
      integral_nonneg (fun _ => by unfold missBound; positivity)
    simp only [F, Function.comp_def, missIntegral_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal Cell.activationWeight_pos.le, ENNReal.toReal_ofReal hp,
      tariff_observationScale ht ht1.le, div_eq_mul_inv, mul_inv]
    ring
  have hsum : Tendsto (fun t => ∑ i, F t i) cheapLimit (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ h
  apply hsum.congr
  intro t
  unfold F missPenalty
  rw [← Finset.sum_div]
  congr 1
  symm
  apply ENNReal.toReal_sum
  intro i _
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (missIntegral_finite _ _ _ _ _)

#print axioms missPenalty_limit
end Journal.Receiver

