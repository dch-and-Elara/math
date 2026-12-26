import ModeUpper.Finite

namespace Journal.ModeUpper

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Window Journal.WindowProjection
open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

variable {d : ℕ}

private theorem eventually_perpendicularMass_ge (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in cheapLimit, ∀ e : Signal d, ‖e‖ = 1 →
      1 - η ≤ (perpendicularMass e (Real.log (observationScale t))).toReal := by
  have hcover : (⋃ r : ℝ, Metric.closedBall (0 : Signal d) r) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨dist x 0, Metric.mem_closedBall.mpr le_rfl⟩
  have hball : Tendsto (fun r : ℝ => sourceLaw d 1 (Metric.closedBall (0 : Signal d) r))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, hcover, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := sourceLaw d 1)
        (s := fun r : ℝ => Metric.closedBall (0 : Signal d) r)
        (fun _ _ h => Metric.closedBall_subset_closedBall h)
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (hball.comp (Real.tendsto_log_atTop.comp observationScale_tendsto))
  have hreal : Tendsto
      (fun t => (sourceLaw d 1 (Metric.closedBall (0 : Signal d) (Real.log (observationScale t)))).toReal)
      cheapLimit (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using h
  filter_upwards [(tendsto_order.mp hreal).1 (1 - η) (by linarith)] with t ht e he
  refine ht.le.trans (ENNReal.toReal_mono
    ((perpendicularMass_le_one e _).trans_lt ENNReal.one_lt_top).ne ?_)
  apply measure_mono
  intro y hy
  exact (transverse_norm_le he y).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)

private theorem windowReach_le {σ ε t H : ℝ} (ha : 2 < signalRadius σ)
    (hR1 : 1 ≤ observationScale t) (hH : |H / observationScale t - signalRadius σ| ≤ 1) :
    windowReach σ ε t H ≤ (3 * signalRadius σ + ε + 2) * observationScale t := by
  let R := observationScale t
  let a := signalRadius σ
  let Y := observationLevel σ R
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hlog₀ := Real.log_nonneg hR1
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (by linarith)
  have hlogDiv : Real.log R / R ≤ R :=
    ((div_le_iff₀ hR).mpr (by simpa using hlog) : Real.log R / R ≤ 1).trans hR1
  have hc : 0 ≤ crossoverSlope σ := by unfold crossoverSlope; linarith only [ha]
  have hY₀ : 0 ≤ Y :=
    add_nonneg (mul_nonneg hc hR.le) (div_nonneg (mul_nonneg ha₀ hlog₀) hR.le)
  have hY : Y ≤ (a - 1) * R + a * R := by
    change (a - 1) * R + a * Real.log R / R ≤ _
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogDiv ha₀)
  have hHa := abs_le.mp hH
  have hH₀ : 0 ≤ H := by
    have h : 0 ≤ H / R := by linarith only [hHa.1, ha]
    simpa only [zero_mul] using (le_div_iff₀ hR).mp h
  have hH₁ : H ≤ (a + 1) * R := (div_le_iff₀ hR).mp (by linarith only [hHa.2])
  have hYH := abs_sub_le Y 0 H
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hY₀, abs_of_nonneg hH₀] at hYH
  change |Y - H| + ε * R + Real.log R ≤ (3 * a + ε + 2) * R
  linarith only [hYH, hY, hH₁, hlog, hR.le]

private theorem product_weight_close {η q p k : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hp : 1 - η ≤ p) (hp1 : p ≤ 1) (hk : 1 - η ≤ k) (hk1 : k ≤ 1)
    (hq : 1 - η ≤ q) (hq1 : q ≤ 1 + η) :
    |(1 - η) * p * k * q ^ 2 - 1| ≤ 5 * η := by
  let r := 1 - η
  have hr : 0 ≤ r := sub_nonneg.mpr hη1
  have hp₀ := hr.trans hp
  have hk₀ := hr.trans hk
  have hq₀ := hr.trans hq
  have hlow : r ^ 5 ≤ r * p * k * q ^ 2 := by
    rw [show r ^ 5 = (r * r * r) * r ^ 2 by ring]
    have hpr := mul_le_mul_of_nonneg_left hp hr
    have hkr := mul_le_mul hpr hk hr (mul_nonneg hr hp₀)
    exact mul_le_mul hkr (pow_le_pow_left₀ hr hq 2) (sq_nonneg _) (by positivity)
  have hbern := one_add_mul_sub_le_pow (a := r) (by linarith : -1 ≤ r) 5
  norm_num at hbern
  have hmul : r * p * k ≤ 1 := by
    have hr1 : r ≤ 1 := by dsimp [r]; linarith only [hη]
    have h := mul_le_mul (mul_le_mul hr1 hp1 hp₀ zero_le_one) hk1 hk₀ (by norm_num : 0 ≤ (1 : ℝ) * 1)
    simpa only [one_mul] using h
  have hupper : r * p * k * q ^ 2 ≤ (1 + η) ^ 2 := by
    simpa only [one_mul] using mul_le_mul hmul (pow_le_pow_left₀ hq₀ hq1 2) (sq_nonneg _) zero_le_one
  change |r * p * k * q ^ 2 - 1| ≤ _
  apply abs_le.mpr
  constructor
  · have hbern' := hbern.trans hlow
    dsimp [r] at hbern'
    linarith only [hbern']
  · nlinarith only [hupper, mul_nonneg hη (sub_nonneg.mpr hη1), hη]

/-- A uniform small-t bound on the physical one-mode gain. The same positive
tolerance is used for relative height, log mass and the central weight. -/
theorem eventually_modeGain_le {σ ε ζ u : ℝ} (hσ : 1 / 2 < σ) (hε : 0 < ε)
    (hζ : 0 < ζ) (hu : gaussianScalarMaximum σ < u) (d : ℕ) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ t in cheapLimit,
      ∀ (p : DeterministicPolicy d) (e : Signal d) (S : Set (Signal d)) (H m : ℝ),
        ‖e‖ = 1 → MeasurableSet S →
        |H / observationScale t - signalRadius σ| ≤ δ →
        Real.log m ≤ δ * observationScale t ^ 2 →
        (sourceLaw d σ).real S = m * rareMassScale σ t →
        (∀ x ∈ S, ‖p.sender x - H • e‖ ≤ t ^ ζ) →
        modeGain σ ε t H (1 - δ) p e S ≤ ((u * t * rareMassScale σ t : ℝ) : EReal) := by
  obtain ⟨Δ, hΔ, hc⟩ := classicalScalarComparison hσ hε hu
  let δ := min (Δ / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδΔ : δ ≤ Δ / 8 := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
  have hδ1 : δ < 1 := by linarith only [hδ₁]
  refine ⟨δ, hδ, hδ1, ?_⟩
  let a := signalRadius σ
  let K := 3 * a + ε + 2
  have ha : 2 < a := signalRadius_gt_two hσ
  have ha₀ : 0 < a := by linarith only [ha]
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  have hbR : ∀ᶠ t in cheapLimit, 0 < sourceLevel σ (observationScale t) / observationScale t :=
    (tendsto_order.mp ((sourceLevel_div_tendsto σ).comp observationScale_tendsto)).1 0
      (rareSlope_pos hσ)
  have hbase : ∀ᶠ t in cheapLimit,
      |2 * σ * (sourceLevel σ (observationScale t) / observationScale t) - a| < Δ / 2 := by
    have hlim := ((sourceLevel_div_tendsto σ).comp observationScale_tendsto).const_mul (2 * σ)
    rw [sourceSlope_height] at hlim
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds a (half_pos hΔ))] with t h
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_def] using h
  have hkNear : ∀ᶠ t in cheapLimit, 1 - δ ≤ likelihoodFactor (K * observationScale t) (t ^ ζ) :=
    ((tendsto_order.mp (likelihoodFactor_cheapLimit K hζ)).1 (1 - δ) (by linarith)).mono
      fun _ h => h.le
  filter_upwards [hc, ht, hbR, hbase, hkNear, eventually_perpendicularMass_ge d hδ,
    observationScale_tendsto.eventually (eventually_ge_atTop (max 1 δ⁻¹))]
    with t hscalar ht hb hbase hkNear hpNear hRbig
  intro p e S H m he hS hheight hlog hmass hmode
  let R := observationScale t
  let τ := t ^ ζ
  let L := windowReach σ ε t H
  let w := modeWeight σ ε t H τ (1 - δ) e
  let z := R * (H - 2 * σ * sourceLevel σ R)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hRbig
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hP : 0 < rareMassScale σ t := div_pos (phi_pos _) hR
  have hm : 0 ≤ m := by
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos h hP
    linarith only [hneg, hmass, measureReal_nonneg (μ := sourceLaw d σ) (s := S)]
  have hτ : 0 ≤ τ := Real.rpow_nonneg ht.1.le _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hζ.le
  have hδR : 1 ≤ δ * R := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right 1 δ⁻¹).trans hRbig) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hτR : τ / R ≤ δ :=
    (div_le_iff₀ hR).mpr (hτ1.trans hδR)
  have hheight' := abs_le.mp hheight
  have hH : τ ≤ H := by
    have hH1 : 1 ≤ H / R := by linarith only [hheight'.1, ha, hδ₁]
    exact hτ1.trans (hR1.trans (by simpa only [one_mul] using (le_div_iff₀ hR).mp hH1))
  have hzH : height σ R z = H := by
    unfold height z
    rw [mul_div_cancel_left₀ _ hR.ne']
    ring
  have hz : |z| ≤ Δ * R ^ 2 := by
    have habs := abs_sub_le (H / R) a (2 * σ * (sourceLevel σ R / R))
    rw [abs_sub_comm a] at habs
    have h : |H / R - 2 * σ * (sourceLevel σ R / R)| ≤ Δ := by
      linarith only [habs, hheight, hbase, hδΔ, hΔ]
    have heq : z = (H / R - 2 * σ * (sourceLevel σ R / R)) * R ^ 2 := by
      unfold z
      field_simp [hR.ne']
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg R)]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg R)
  have hhlog : Real.log m ≤ Δ * R ^ 2 :=
    hlog.trans (mul_le_mul_of_nonneg_right (by linarith only [hΔ, hδΔ]) (sq_nonneg R))
  have hL : 0 ≤ L := add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hε.le hR.le))
    (Real.log_nonneg hR1)
  have hLbound : L ≤ K * R := windowReach_le ha hR1 (hheight.trans hδ1.le)
  have hkLow : 1 - δ ≤ likelihoodFactor L τ :=
    hkNear.trans (Real.exp_le_exp.mpr (neg_le_neg
      (add_le_add (mul_le_mul_of_nonneg_right hLbound hτ) le_rfl)))
  let q := (H - τ) / R / a
  have haδ : 0 ≤ δ * (a - 2) := mul_nonneg hδ.le (sub_nonneg.mpr ha.le)
  have hq : 1 - δ ≤ q := by
    apply (le_div_iff₀ ha₀).mpr
    rw [sub_div]
    nlinarith only [hheight'.1, hτR, haδ]
  have hq1 : q ≤ 1 + δ := by
    apply (div_le_iff₀ ha₀).mpr
    rw [sub_div]
    nlinarith only [hheight'.2, div_nonneg hτ hR.le, haδ, hδ.le]
  have hprob1 : (perpendicularMass e (Real.log R)).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (perpendicularMass_le_one e _)).trans_eq ENNReal.toReal_one
  have hwNear : |w - 1| ≤ Δ := by
    have h := product_weight_close hδ.le hδ1.le (hpNear e he) hprob1 hkLow
      (likelihoodFactor_le_one hL hτ) hq hq1
    change |(1 - δ) * (perpendicularMass e (Real.log R)).toReal * likelihoodFactor L τ *
      q ^ 2 - 1| ≤ _ at h
    have hw : w = (1 - δ) * (perpendicularMass e (Real.log R)).toReal * likelihoodFactor L τ * q ^ 2 := by
      unfold w modeWeight effectivePenaltyWeight q
      rw [div_pow]
      ring
    rw [hw]
    exact h.trans (by linarith only [hδΔ, hΔ])
  have hfinite := hscalar m z w hm hhlog hz hwNear
  have hmode' : ∀ x ∈ S, ‖p.sender x - height σ R z • e‖ ≤ τ := by
    rw [hzH]
    exact hmode
  have hbound := modeGain_le_finiteGain hσ hε.le ht.1 ht.2 hm hτ
    (sub_nonneg.mpr hδ1.le) (by linarith only [hδ.le] : 1 - δ ≤ 1)
    hR1 hb (by rw [hzH]; exact hH) p he hS hmass hmode'
  change modeGain σ ε t (height σ R z) (1 - δ) p e S ≤ _ at hbound
  rw [hzH] at hbound
  change modeGain σ ε t H (1 - δ) p e S ≤
    ((t * rareMassScale σ t * finiteGain σ ε R m z w : ℝ) : EReal) at hbound
  refine hbound.trans (EReal.coe_le_coe_iff.mpr ?_)
  have h := mul_le_mul_of_nonneg_left hfinite.le (mul_nonneg ht.1.le hP.le)
  convert h using 1
  ring

/-- The window objective in real arithmetic for finite rare and central costs. -/
theorem modeGain_eq_real_of_finite (σ ε t H : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (p : DeterministicPolicy d) (e : Signal d) (S : Set (Signal d))
    (hr : rareTrackingOn σ p S (modeWindow σ ε t e) ≠ ⊤)
    (hc : centralTrackingOn p (modeWindow σ ε t e) ≠ ⊤) :
    modeGain σ ε t H β p e S =
      ((t * (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) -
        (rareTrackingOn σ p S (modeWindow σ ε t e)).toReal -
        β * (centralTrackingOn p (modeWindow σ ε t e)).toReal : ℝ) : EReal) := by
  let A := rareTrackingOn σ p S (modeWindow σ ε t e)
  let B := centralTrackingOn p (modeWindow σ ε t e)
  have hweighted : ENNReal.ofReal β * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc
  have hsum : A + ENNReal.ofReal β * B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hr, hweighted⟩
  unfold modeGain
  change ((t * (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) : ℝ) : EReal) -
    ((A + ENNReal.ofReal β * B : ℝ≥0∞) : EReal) = _
  rw [← EReal.coe_ennreal_toReal hsum, ENNReal.toReal_add hr hweighted, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hβ, ← EReal.coe_sub]
  congr 1
  change _ - (A.toReal + β * B.toReal) = _ - A.toReal - β * B.toReal
  ring
#print axioms eventually_modeGain_le

end
end Journal.ModeUpper
