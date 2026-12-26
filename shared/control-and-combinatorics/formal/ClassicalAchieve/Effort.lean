import ClassicalAchieve.Witness

namespace Journal.ClassicalAchieve

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

def effort (σ : ℝ) (p : DeterministicPolicy d) : ℝ :=
  ∫ x, ‖p.sender x - x‖ ^ 2 ∂sourceLaw d σ

def affineEffort (d : ℕ) (σ t : ℝ) : ℝ :=
  ∫ x : Signal d, ‖affineSlope σ t • x - x‖ ^ 2 ∂sourceLaw d σ

theorem integrable_displacement {p : DeterministicPolicy d} {a b : ℝ}
    (hp : ∀ x, ‖p.sender x‖ ≤ a * ‖x‖ + b) (σ : ℝ) :
    Integrable (fun x => ‖p.sender x - x‖ ^ 2) (sourceLaw d σ) := by
  apply (((source_square_integrable d σ).const_mul (2 * (a+1)^2)).add
    (integrable_const (2*b^2))).mono'
    (((p.sender_measurable.sub measurable_id).norm.pow_const 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hh : ‖p.sender x - x‖ ≤ (a+1)*‖x‖ + b :=
    (norm_sub_le _ _).trans (by linarith [hp x])
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  change ‖p.sender x - x‖^2 ≤ 2 * (a+1)^2 * ‖x‖^2 + 2*b^2
  nlinarith only [hs, sq_nonneg ((a+1)*‖x‖ - b)]

theorem witness_effort_integrable (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) :
    Integrable (fun x => ‖(witness e σ m z r t).sender x - x‖^2) (sourceLaw d σ) :=
  integrable_displacement (sender_norm e he σ m z r t) σ

private theorem affine_displacement_integrable (σ α : ℝ) :
    Integrable (fun x : Signal d => ‖α • x - x‖ ^ 2) (sourceLaw d σ) := by
  have h (x : Signal d) : α • x - x = (α - 1) • x := by simp [sub_smul]
  simp_rw [h, norm_smul, mul_pow]
  exact (source_square_integrable d σ).const_mul _

private theorem centre_displacement_integrable (σ : ℝ) (c : Signal d) :
    Integrable (fun x : Signal d => ‖c - x‖ ^ 2) (sourceLaw d σ) := by
  have h := LinearControl.integrable_source_affine_sq σ
    (-ContinuousLinearMap.id ℝ (Signal d)) c
  simpa [sub_eq_add_neg, add_comm] using h

/-- Exact gain in sender effort under the original source law. -/
theorem effort_difference (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) :
    affineEffort d σ t - effort σ (witness e σ m z r t) =
      ∑ i, senderImprovement σ (affineSlope σ t) (centres e σ z (observationScale t) i)
        (plateaux e σ m t i) := by
  classical
  let s := plateaux e σ m t
  let c := centres e σ z (observationScale t)
  let a := affineSlope σ t
  let f (i : ι) (x : Signal d) := ‖a • x - x‖^2 - ‖c i - x‖^2
  let g (i : ι) := (s i).indicator (f i)
  unfold affineEffort effort
  rw [← integral_sub (affine_displacement_integrable _ _) (witness_effort_integrable e he ..)]
  have h (x : Signal d) :
      ‖a • x - x‖^2 - ‖(witness e σ m z r t).sender x - x‖^2 = ∑ i, g i x := by
    by_cases hx : ∃ i, x ∈ s i
    · obtain ⟨i, hi⟩ := hx
      rw [sender_on hi, Finset.sum_eq_single i]
      · exact (Set.indicator_of_mem hi (f i)).symm
      · intro j _ hj
        exact Set.indicator_of_notMem (fun hh =>
          Set.disjoint_left.mp (assigned_disjoint e _ _ _ hj) hh hi) (f j)
      · simp
    · have hx' := not_exists.mp hx
      rw [sender_off hx', sub_self]
      simp [g, Set.indicator_of_notMem (hx' _)]
  change (∫ x, ‖a • x - x‖^2 - ‖(witness e σ m z r t).sender x - x‖^2 ∂sourceLaw d σ) = _
  simp_rw [h]
  have hmeas (i : ι) : MeasurableSet (s i) := assigned_measurable _ _ _ _ i
  have hg (i : ι) : Integrable (g i) (sourceLaw d σ) :=
    ((affine_displacement_integrable σ a).sub
      (centre_displacement_integrable σ (c i))).indicator (hmeas i)
  rw [integral_finsetSum _ (fun i _ => hg i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hmeas i)

def effortLimit (σ m z : ℝ) : ℝ :=
  signalRadius σ * m * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z)

theorem effort_gain_limit (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m : ℝ} (hs : 1 / 2 < σ) (hm : 0 < m) (z r : ℝ) :
    Tendsto (fun t => (affineEffort d σ t - effort σ (witness e σ m z r t)) /
      rareMassScale σ t) cheapLimit (𝓝 ((Fintype.card ι : ℝ) * effortLimit σ m z)) := by
  have H (i : ι) (_ : i ∈ Finset.univ) := senderImprovement_limit e (fun _ => m) hs he hi i hm z
    (affineSlope_limit σ)
  have h := tendsto_finsetSum Finset.univ H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply h.congr
  intro t
  rw [effort_difference e he, Finset.sum_div]
  rfl

theorem witness_finiteMoments (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) : FiniteActionMoments σ (witness e σ m z r t).toNonSignaling := by
  let p := witness e σ m z r t
  let a := |affineSlope σ t|
  let b := |height σ (observationScale t) z|
  let f (x : Signal d) := 5 * (a * ‖x‖)^2 + 14 * b^2
  let g (n : Signal d) := 3 * ‖n‖^2
  have h (x n : Signal d) :
      ‖p.sender x‖^2 + ‖p.receiver (n + p.sender x)‖^2 ≤ f x + g n := by
    have hu := sender_norm e he σ m z r t x
    have hv := receiver_norm e he σ m z r t (n + p.sender x)
    have hv' : ‖p.receiver (n + p.sender x)‖ ≤ a * ‖x‖ + 2*b + ‖n‖ := by
      dsimp [p, a, b]
      linarith [norm_add_le n (p.sender x)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hv' 2
    change _ ≤ (5 * (a * ‖x‖)^2 + 14 * b^2) + 3 * ‖n‖^2
    change ‖p.sender x‖^2 ≤ (a * ‖x‖ + b)^2 at h1
    nlinarith only [h1, h2, sq_nonneg (a * ‖x‖ - b), sq_nonneg (a * ‖x‖ - ‖n‖),
      sq_nonneg (2*b - ‖n‖), sq_nonneg (a * ‖x‖ - 2*b)]
  have hf : Integrable f (sourceLaw d σ) := by
    simp only [f, mul_pow, ← mul_assoc]
    exact ((source_square_integrable d σ).const_mul _).add (integrable_const _)
  have hg : Integrable g (sourceLaw d 1) := (source_square_integrable d 1).const_mul _
  have hf0 (x) : 0 ≤ f x := by unfold f; positivity
  have hg0 (n) : 0 ≤ g n := by unfold g; positivity
  unfold FiniteActionMoments
  rw [LinearControl.deterministic_noise_lintegral p σ (by fun_prop)]
  refine lt_of_le_of_lt (lintegral_mono fun x => lintegral_mono fun n => ENNReal.ofReal_le_ofReal (h x n)) ?_
  simp_rw [ENNReal.ofReal_add (hf0 _) (hg0 _), lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one]
  have hfM : Measurable (fun x => ENNReal.ofReal (f x)) := by unfold f; fun_prop
  rw [lintegral_add_left hfM, lintegral_const, measure_univ, mul_one,
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end

end Journal.ClassicalAchieve
