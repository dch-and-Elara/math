import GeneralRate.Witness

namespace Journal.GeneralRate

open Journal.Gaussian Journal.GeneralSteering Gaussian.Threshold MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

variable {d n N : ℕ}

/-- A quadratic envelope for a missed plateau, satisfying the whole noise
tail estimate without requiring a pointwise bounded observation. -/
noncomputable def missBound (R : ℝ) (q : Signal d) : ℝ :=
  R ^ 2 + ‖q‖ ^ 2

theorem missBound_nonneg (R : ℝ) (q : Signal d) : 0 ≤ missBound R q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem missBound_integrable (d : ℕ) (R : ℝ) :
    Integrable (missBound (d := d) R) (sourceLaw d 1) :=
  (integrable_const _).add (source_square_integrable d 1)

theorem missBound_measurable (d : ℕ) (R : ℝ) : Measurable (missBound (d := d) R) := by
  unfold missBound
  fun_prop

noncomputable def missIntegral (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (r R : ℝ) (i : Fin N) : ℝ :=
  ∫ q in missEvent D e σ z r R i, missBound R q ∂sourceLaw d 1

noncomputable def missPenalty (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) : ℝ :=
  assignedMass e σ m t i * activationWeight D i *
    missIntegral D e σ z r (observationScale t) i

theorem missPenalty_limit (D : SteeringData n N) (e : Fin N → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (m z : Fin N → ℝ) (i : Fin N) (hm : 0 < m i) :
    Tendsto (fun t => missPenalty D e σ m z r t i / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := by
  have hmass := (assignedMass_limit e hσ m he hinj i hm).mul_const (activationWeight D i)
  have hnoise := (missEvent_moment_limit D e hσ hr he hclose z i).comp observationScale_tendsto
  have h := hmass.mul hnoise
  rw [mul_zero] at h
  apply h.congr'
  apply eventually_cheapLimit_iff.mpr
  refine ⟨1, zero_lt_one, fun t ht ht1 => ?_⟩
  simp only [Function.comp_def, missPenalty, missIntegral, missBound,
    tariff_observationScale ht ht1.le, div_eq_mul_inv, mul_inv]
  ring

theorem total_missPenalty_limit (D : SteeringData n N) (e : Fin N → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (m z : Fin N → ℝ) (hm : ∀ i, 0 < m i) :
    Tendsto (fun t => (∑ i, missPenalty D e σ m z r t i) / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := by
  simp_rw [Finset.sum_div]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    missPenalty_limit D e hσ hr he hinj hclose m z i (hm i))

private theorem activationWeight_nonneg (D : SteeringData n N) (i : Fin N) :
    0 ≤ activationWeight D i := by
  rw [← active_probability D ∅ i]
  exact Finset.sum_nonneg (fun _ _ => bornWeight_nonneg D (by simp [OrthogonalOffers]) _ _ _)

private theorem div_add_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (a + b) ≤ 1 := by
  by_cases h : a + b = 0
  · simp [h]
  · exact (div_le_one₀ (lt_of_le_of_ne (add_nonneg ha hb) (fun he => h he.symm))).2 (le_add_of_nonneg_right hb)

private theorem ratio_norm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Signal d) :
    ‖(a / (a + b)) • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha (add_nonneg ha hb))]
  exact mul_le_of_le_one_left (norm_nonneg _) (div_add_le_one ha hb)

private theorem readout_norm_le (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hcent : ∀ i, ‖centers e σ z (observationScale t) i‖ ≤ A) (v : Outcome N) (y : Signal d) :
    ‖(witnessReceiver D e σ m z t).action v y‖ ≤ ‖y‖ + A := by
  let p := affineSlope σ t * σ
  have hbase : ‖Journal.Posterior.gain p • y‖ ≤ ‖y‖ := by
    unfold Journal.Posterior.gain Journal.Posterior.variance
    rw [add_comm 1]
    exact ratio_norm_le (sq_nonneg p) zero_le_one y
  cases v with
  | none => exact hbase.trans (le_add_of_nonneg_right hA)
  | some i =>
    let c := centers e σ z (observationScale t) i
    let a := offerWeight D i * backing σ t y
    let b := activationWeight D i * assignedMass e σ m t i * (noiseLikelihood (y - c)).toReal
    have ha : 0 ≤ a :=
      mul_nonneg ((activationWeight_nonneg D i).trans (activationWeight_le_offerWeight D i))
        (backing_pos σ t y).le
    have hb : 0 ≤ b :=
      mul_nonneg (mul_nonneg (activationWeight_nonneg D i) (assignedMass_nonneg e σ m t i))
        ENNReal.toReal_nonneg
    change ‖(a / (a + b)) • (Journal.Posterior.gain p • y) + (b / (a + b)) • c‖ ≤ _
    have hright : ‖(b / (a + b)) • c‖ ≤ A := by
      rw [add_comm a b]
      exact (ratio_norm_le hb ha c).trans (hcent i)
    exact (norm_add_le _ _).trans (add_le_add ((ratio_norm_le ha hb _).trans hbase) hright)

/-- The actual receiver mixture has a quadratic tracking bound, uniformly
over all finite labels and all Gaussian noise values for small t. -/
theorem witness_readout_sq_bound_eventually (D : SteeringData n N)
    (e : Fin N → Signal d) {σ : ℝ} (hσ : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1)
    (m z : Fin N → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in cheapLimit, ∀ (i : Fin N) (v : Outcome N) (q : Signal d),
      ‖centers e σ z (observationScale t) i -
        (witnessReceiver D e σ m z t).action v (centers e σ z (observationScale t) i + q)‖ ^ 2
      ≤ C * missBound (observationScale t) q := by
  let L := signalRadius σ + 1
  have hL : 0 < L := by dsimp only [L]; linarith [signalRadius_gt_two hσ]
  let C := 18 * L ^ 2 + 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hcenter (i : Fin N) :
      ∀ᶠ R : ℝ in atTop, ‖centers e σ z R i‖ ≤ L * R := by
    have hlo : 0 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
    have hhi : signalRadius σ < L := by dsimp only [L]; linarith
    have hlim := plateau_height_limit σ (z i)
    filter_upwards [hlim.eventually (Ioi_mem_nhds hlo), hlim.eventually (Iio_mem_nhds hhi),
      eventually_gt_atTop (0 : ℝ)] with R h₁ h₂ hR
    have hpos : 0 < height σ R (z i) := (div_pos_iff_of_pos_right hR).mp h₁
    rw [centers, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, he i, mul_one]
    exact (div_le_iff₀ hR).mp h₂.le
  have hev : ∀ᶠ R : ℝ in atTop, ∀ i, ‖centers e σ z R i‖ ≤ L * R :=
    Filter.eventually_all.2 hcenter
  filter_upwards [observationScale_tendsto.eventually hev, observationScale_tendsto.eventually
    (eventually_ge_atTop (0 : ℝ))] with t hcent ht
  intro i v q
  let R := observationScale t
  let c := centers e σ z R i
  let V := (witnessReceiver D e σ m z t).action v (c + q)
  have hA : 0 ≤ L * R := mul_nonneg hL.le ht
  have hv := readout_norm_le D e σ m z t hA hcent v (c + q)
  have hnorm : ‖c - V‖ ≤ 3 * (L * R) + ‖q‖ :=
    (norm_sub_le _ _).trans (by
      change ‖c‖ + ‖V‖ ≤ _
      linarith [hcent i, norm_add_le c q])
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  have hquad : (3 * (L * R) + ‖q‖) ^ 2 ≤ 18 * L ^ 2 * R ^ 2 + 2 * ‖q‖ ^ 2 := by
    nlinarith only [sq_nonneg (3 * (L * R) - ‖q‖)]
  refine hquad.trans ?_
  unfold missBound
  dsimp only [C]
  nlinarith only [sq_nonneg R, mul_nonneg (sq_nonneg L) (sq_nonneg ‖q‖)]

/-- The actual finite Born tracking integrand on a missed active branch is
bounded by its activation weight times the same quadratic envelope. -/
theorem witness_miss_tracking_integrand_bound_eventually (D : SteeringData n N)
    (e : Fin N → Signal d) {σ : ℝ} (hσ : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1)
    (m z : Fin N → ℝ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in cheapLimit, ∀ (i : Fin N) (x q : Signal d),
      x ∈ sourceCell e σ m t i →
      let c := centers e σ z (observationScale t) i
      let y := c + q
      (∑ v : Outcome N, bornWeight D ((witnessSender e σ m z t).mode x)
        ((witnessOffers D e σ z r t).labels y) (some i) v *
        ‖c - (witnessReceiver D e σ m z t).action v y‖ ^ 2) ≤
        activationWeight D i * (C * missBound (observationScale t) q) := by
  obtain ⟨C, hC, h⟩ := witness_readout_sq_bound_eventually D e hσ he m z
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  intro i x q hx c y
  calc
    _ ≤ ∑ v : Outcome N, bornWeight D ((witnessSender e σ m z t).mode x)
        ((witnessOffers D e σ z r t).labels y) (some i) v *
        (C * missBound (observationScale t) q) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (ht i v q)
        (bornWeight_nonneg D ((witnessOffers D e σ z r t).orthogonal y) _ _ _)
    _ = _ := by rw [← Finset.sum_mul, witness_active_prob D e σ m z r t hx]

#print axioms missPenalty_limit
#print axioms total_missPenalty_limit
#print axioms witness_readout_sq_bound_eventually
#print axioms witness_miss_tracking_integrand_bound_eventually

end Journal.GeneralRate
