import Exclusion.Geometry
import Localization.Asymptotic

namespace Journal.Exclusion

open Journal.Gaussian Journal.Comparison Journal.Localization MeasureTheory Metric Filter Set
open scoped ENNReal Topology

variable {d : ℕ}

noncomputable def rescale (R : ℝ) (W : Set (Signal d)) : Set (Signal d) :=
  (fun y : Signal d => R⁻¹ • y) ⁻¹' W

theorem measurableSet_rescale {R : ℝ} {W : Set (Signal d)} (hW : MeasurableSet W) :
    MeasurableSet (rescale R W) := hW.preimage (by fun_prop)

noncomputable def boxEvent {σ : ℝ} {x u : Signal d} (box : Box σ x u) (a κ t : ℝ) : Set (SenderMark d) :=
  {m | m ∈ discarded a (κ * observationScale t) ∧
    m.1 ∈ rescale (observationScale t) box.source ∧ m.2 ∈ rescale (observationScale t) box.action}

theorem measurableSet_boxEvent {σ : ℝ} {x u : Signal d} (box : Box σ x u) (a κ t : ℝ) :
    MeasurableSet (boxEvent box a κ t) := by
  have hD : MeasurableSet (discarded (d := d) a (κ * observationScale t)) :=
    measurableSet_lt measurable_const (measurable_senderDisplacement a).norm
  have hI : MeasurableSet (rescale (observationScale t) box.source) := measurableSet_rescale isOpen_ball.measurableSet
  have hU : MeasurableSet (rescale (observationScale t) box.action) := measurableSet_rescale isOpen_ball.measurableSet
  exact hD.inter ((hI.preimage measurable_fst).inter (hU.preimage measurable_snd))

noncomputable def discardMass (σ κ t a : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  (senderLaw σ p).real (discarded a (κ * observationScale t))

noncomputable def boxMass {σ : ℝ} {x u : Signal d} (box : Box σ x u) (κ t a : ℝ)
    (p : NonSignalingPolicy d) : ℝ :=
  (senderLaw σ p).real (boxEvent box a κ t)

/-- The three nonnegative budgets from `@coarse` used by the box argument. -/
structure CoarseBudget (σ κ t a b K : ℝ) (p : NonSignalingPolicy d) : Prop where
  sender : senderEnergy σ a (κ * observationScale t) p ≤
    ENNReal.ofReal (K * discardMass σ κ t a p * observationScale t ^ 2)
  retained : retainedTracking σ a b (κ * observationScale t) p ≤
    ENNReal.ofReal (K * discardMass σ κ t a p * t * observationScale t ^ 2)
  discarded : discardedTracking σ a (κ * observationScale t) p ≤
    ENNReal.ofReal (K * discardMass σ κ t a p * t * observationScale t ^ 2)

private theorem norm_eq_scale {R : ℝ} (hR : 0 < R) (y : Signal d) :
    ‖y‖ = ‖R⁻¹ • y‖ * R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_comm R⁻¹,
    mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]

private theorem source_tail_absorbed (σ z B : ℝ) (hσ : 0 < σ) (hz : 0 < z) (hB : 0 ≤ B) :
    ∃ a₀ > 0, ∀ t a : ℝ, 0 < t → t < 1 → |a| ≤ a₀ →
      (sourceTail d σ a (z * observationScale t)).toReal ≤ (2 : ℝ) ^ d * t ^ B := by
  let c := (σ⁻¹) ^ 2 - ((2 * σ)⁻¹) ^ 2
  have hS : 0 < 2 * σ := by positivity
  have hc : 0 < c := by
    apply sub_pos.mpr
    apply pow_lt_pow_left₀ ((inv_lt_inv₀ hS hσ).mpr (by linarith only [hσ])) (inv_nonneg.mpr hS.le) (by decide)
  let r := (B + 1) / c + 1
  have hr₁ : 1 ≤ r := le_add_of_nonneg_left (div_nonneg (by linarith only [hB]) hc.le)
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hp : B ≤ r ^ 2 * c := by
    have hrc : r * c = B + 1 + c := by dsimp [r]; field_simp [hc.ne']
    have hr₂ : r ≤ r ^ 2 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
    exact (by linarith only [hc, hrc] : B ≤ r * c).trans (mul_le_mul_of_nonneg_right hr₂ hc.le)
  refine ⟨z / r, div_pos hz hr, ?_⟩
  intro t a ht ht₁ ha
  obtain ⟨hR, hscale⟩ := observationScale_parameters ht ht₁
  have h := sourceTail_at_scale_le (d := d) σ (2 * σ) a z r (observationScale t) t hσ
    (by linarith only [hσ]) hr.le hR ht hscale ((le_div_iff₀ hr).mp ha)
  have hcoef : 2 * σ / σ = 2 := by field_simp [hσ.ne']
  rw [hcoef] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans <| by
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁.le hp) (by positivity)

private theorem eventually_power_sum_lt (C₁ C₂ C₃ C₄ e₁ e₂ e₃ M : ℝ)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) (hM : 0 < M) :
    ∀ᶠ t in cheapLimit, C₁ * (C₂ * t ^ e₁ + C₃ * t ^ e₂) + C₄ * t ^ e₃ < M := by
  have hpow {e : ℝ} (he : 0 < e) : Tendsto (fun t : ℝ => t ^ e) cheapLimit (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [Function.comp_def, Real.zero_rpow he.ne'] using
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp ht
  have hlim : Tendsto (fun t : ℝ => C₁ * (C₂ * t ^ e₁ + C₃ * t ^ e₂) + C₄ * t ^ e₃)
      cheapLimit (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((((hpow he₁).const_mul C₂).add ((hpow he₂).const_mul C₃)).const_mul C₁).add ((hpow he₃).const_mul C₄)
  exact hlim.eventually (gt_mem_nhds hM)

/-- Uniform box exclusion under the coarse budgets and the global polynomial lower bound on
    nonzero discarded mass. The tested box mass is unconstrained before the conclusion. -/
theorem Box.eventually_box_mass_le {σ : ℝ} {x u : Signal d} (box : Box σ x u)
    (hσ : 0 < σ) (κ K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ a₀ > 0, ∀ᶠ t in cheapLimit, ∀ (a b : ℝ) (p : NonSignalingPolicy d),
      |a| ≤ a₀ → 0 ≤ b → b ≤ 1 → b * box.r ≤ box.z →
      (discardMass σ κ t a p = 0 ∨ t ^ B ≤ discardMass σ κ t a p) →
      CoarseBudget σ κ t a b K p → boxMass box κ t a p ≤ discardMass σ κ t a p * t ^ box.v := by
  let C₁ := (box.widerSigma / σ) ^ d
  let C₂ := 1 + K / box.z ^ 2 + (2 : ℝ) ^ d
  let C₃ := K / box.z ^ 2
  let C₄ := K / box.g ^ 2
  let α := 1 - (box.r + 2 * box.z) ^ 2
  let β := 1 - box.τ ^ 2
  let M := (sourceLaw d 1).real box.observations
  have hC₁ : 0 ≤ C₁ := pow_nonneg (div_nonneg (hσ.le.trans box.sigma_le) hσ.le) _
  have hW : IsOpen box.observations := isOpen_ball
  have hM : 0 < M := by
    have hn := observationMass_rescaled_pos (R := 1) zero_lt_one hW box.observations_nonempty
    rw [observationMass_rescaled zero_lt_one hW.measurableSet] at hn
    exact ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  obtain ⟨a₀, ha₀, htail⟩ := source_tail_absorbed (d := d) σ box.z B hσ box.z_pos hB
  have hsmall := eventually_power_sum_lt C₁ C₂ C₃ C₄ (box.ξ - box.v) (box.ξ + α - box.v)
    (β - box.v) M (sub_pos.mpr box.source_gap) (sub_pos.mpr box.likelihood_gap) (sub_pos.mpr box.noise_gap) hM
  have hlarge : ∀ᶠ t in cheapLimit, 1 ≤ observationScale t := (tendsto_atTop.mp observationScale_tendsto_atTop) 1
  have htpos : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 := eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht, ht'⟩⟩
  refine ⟨a₀, ha₀, ?_⟩
  filter_upwards [hsmall, hlarge, htpos] with t hsmall hlarge ⟨ht, ht₁⟩
  intro a b p ha hb hb₁ hbz hq hbudget
  let R := observationScale t
  let W := rescale R box.observations
  let I := rescale R box.source
  let A := boxEvent box a κ t
  let q := discardMass σ κ t a p
  let qA := boxMass box κ t a p
  let qI := (sourceLaw d σ).real I
  let Q := (receiverMass p W (receiverTail (3 * (box.z * R))) (referenceDensity d R)).toReal
  obtain ⟨hR, hscale⟩ := observationScale_parameters ht ht₁
  have hq_nonneg : 0 ≤ q := ENNReal.toReal_nonneg
  have hA : MeasurableSet A := measurableSet_boxEvent box a κ t
  have hAI : A ⊆ Prod.fst ⁻¹' I := fun _ h => h.2.1
  have hAD : A ⊆ discarded a (κ * R) := fun _ h => h.1
  have hqA : qA ≤ q := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hAD)
  rcases hq with hqzero | hqfloor
  · change q = 0 at hqzero
    change qA ≤ q * t ^ box.v
    rw [hqzero, zero_mul]
    exact hqA.trans_eq hqzero
  have hqp : 0 < q := (Real.rpow_pos_of_pos ht B).trans_le hqfloor
  have hIt : MeasurableSet I := measurableSet_rescale isOpen_ball.measurableSet
  have hWt : MeasurableSet W := measurableSet_rescale hW.measurableSet
  have hWnorm (y : Signal d) (hy : y ∈ W) : ‖y‖ ≤ box.r * R := by
    rw [norm_eq_scale hR y]
    exact mul_le_mul_of_nonneg_right (box.observation_norm _ hy) hR.le
  have hgap (m : SenderMark d) (hm : m ∈ A) : (3 * box.z + box.g) * R ≤ ‖m.2‖ := by
    rw [norm_eq_scale hR m.2]
    exact mul_le_mul_of_nonneg_right (box.tracking_gap _ hm.2.2) hR.le
  have hdist (m : SenderMark d) (hm : m ∈ A) (y : Signal d) (hy : y ∈ W) : ‖y - m.2‖ ≤ box.τ * R := by
    rw [norm_eq_scale hR (y - m.2), smul_sub]
    exact mul_le_mul_of_nonneg_right (box.observation_dist _ hm.2.2 _ hy) hR.le
  have hsource (x' : Signal d) (hx' : x' ∈ I) : box.sourceLower * R ≤ ‖x'‖ := by
    rw [norm_eq_scale hR x']
    exact mul_le_mul_of_nonneg_right (box.source_norm _ hx') hR.le
  have hI' : qI ≤ C₁ * t ^ box.ξ := by
    have h := source_box_mass_le σ box.widerSigma box.sourceLower R t hσ box.sigma_le
      box.sourceLower_pos.le hR ht hscale hIt hsource
    rw [box.source_exponent] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hM' : (sourceLaw d R).real W = M := by
    exact congrArg ENNReal.toReal ((observationMass_reference hR hWt).symm.trans
      (observationMass_rescaled hR hW.measurableSet))
  have hRpow : 1 ≤ R ^ d := one_le_pow₀ hlarge
  have htail' : (sourceTail d σ a (box.z * R)).toReal ≤ (2 : ℝ) ^ d * q :=
    (htail t a ht ht₁ ha).trans (mul_le_mul_of_nonneg_left hqfloor (by positivity))
  have hSfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget.sender
  have hRfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget.retained
  have hDfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget.discarded
  have hs := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget.sender).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK hq_nonneg) (sq_nonneg R)))
  have hret := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget.retained).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hK hq_nonneg) ht.le) (sq_nonneg R)))
  have hdisc := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget.discarded).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hK hq_nonneg) ht.le) (sq_nonneg R)))
  have hQ : Q ≤ q * (C₂ + C₃ * t ^ α) := by
    have h := local_at_scale σ a b κ box.z box.r R t K K p ht hR hscale box.z_pos hb hb₁ hbz
      hWt hWnorm hSfinite hRfinite hs hret
    have hterm : t ^ α / R ^ d ≤ t ^ α := (div_le_iff₀ (pow_pos hR _)).mpr
      (le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) hRpow)
    calc
      _ ≤ (1 + C₃) * q + (sourceTail d σ a (box.z * R)).toReal + C₃ * q * (t ^ α / R ^ d) := h
      _ ≤ (1 + C₃) * q + (2 : ℝ) ^ d * q + C₃ * q * t ^ α := add_le_add
        (add_le_add le_rfl htail') (mul_le_mul_of_nonneg_left hterm (by dsimp [C₃]; positivity))
      _ = _ := by dsimp [C₂, C₃]; ring
  have hdrop : qA * M ≤ qI * Q + C₄ * q * t ^ β := by
    have h := drop_tracking_at_scale σ a κ (3 * box.z) box.g box.τ R t K p ht hR hscale box.g_pos
      hA hIt hWt hAI hAD hgap hdist hDfinite hdisc
    rw [hM', show 3 * box.z * R = 3 * (box.z * R) by ring] at h
    have hterm : t ^ β / R ^ d ≤ t ^ β := (div_le_iff₀ (pow_pos hR _)).mpr
      (le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) hRpow)
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm
      (mul_nonneg (div_nonneg hK (sq_nonneg box.g)) hq_nonneg)))
  change qA ≤ q * t ^ box.v
  by_contra! hbad
  have hex := observation_le_of_power_bounds ht hqp zero_lt_one hM.le ENNReal.toReal_nonneg
    (by simpa only [one_mul] using hbad.le) hI' hC₁ hQ hdrop
  rw [div_one, div_one] at hex
  exact hsmall.not_ge hex

theorem Box.eventually_box_mass_le_small_slopes {σ : ℝ} {x u : Signal d} (box : Box σ x u)
    (hσ : 0 < σ) (κ K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ a₀ > 0, ∃ b₀ > 0, ∀ᶠ t in cheapLimit, ∀ (a b : ℝ) (p : NonSignalingPolicy d),
      |a| ≤ a₀ → 0 ≤ b → b ≤ b₀ →
      (discardMass σ κ t a p = 0 ∨ t ^ B ≤ discardMass σ κ t a p) →
      CoarseBudget σ κ t a b K p → boxMass box κ t a p ≤ discardMass σ κ t a p * t ^ box.v := by
  obtain ⟨a₀, ha₀, h⟩ := box.eventually_box_mass_le hσ κ K B hK hB
  let b₀ := min 1 (box.z / box.r)
  refine ⟨a₀, ha₀, b₀, lt_min zero_lt_one (div_pos box.z_pos box.r_pos), ?_⟩
  filter_upwards [h] with t ht
  intro a b p ha hb hb₀ hq hbudget
  exact ht a b p ha hb (hb₀.trans (min_le_left _ _))
    ((le_div_iff₀ box.r_pos).mp (hb₀.trans (min_le_right _ _))) hq hbudget

/-- The single-box uniform exclusion result, with the geometry supplied by the strict radius violation. -/
theorem exists_eventually_box_mass_le (σ κ K B : ℝ) (x u : Signal d)
    (hσ : 0 < σ) (hκ : 0 < κ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hx : 0 < ‖x‖) (hu : κ ≤ ‖u‖) (hbad : ‖u‖ < 1 + √(1 + ‖x‖ ^ 2 / σ ^ 2)) :
    ∃ (box : Box σ x u), ∃ a₀ > 0, ∃ b₀ > 0, ∀ᶠ t in cheapLimit, ∀ (a b : ℝ) (p : NonSignalingPolicy d),
      |a| ≤ a₀ → 0 ≤ b → b ≤ b₀ →
      (discardMass σ κ t a p = 0 ∨ t ^ B ≤ discardMass σ κ t a p) →
      CoarseBudget σ κ t a b K p → boxMass box κ t a p ≤ discardMass σ κ t a p * t ^ box.v := by
  obtain ⟨box⟩ := exists_box σ κ x u hσ hκ hx hu hbad
  exact ⟨box, box.eventually_box_mass_le_small_slopes hσ κ K B hK hB⟩

end Journal.Exclusion

#print axioms Journal.Exclusion.Box.eventually_box_mass_le
#print axioms Journal.Exclusion.exists_eventually_box_mass_le
