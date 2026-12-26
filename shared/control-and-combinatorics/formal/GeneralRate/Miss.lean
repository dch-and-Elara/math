import GeneralSteering.Candidates
import Gaussian.Bisector
import Separation.NoiseMoment

namespace Journal.GeneralRate

open Journal.Gaussian Journal.GeneralSteering Gaussian.Threshold MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology BigOperators

variable {d n N : ℕ}

noncomputable def centers (e : Fin N → Signal d) (σ : ℝ) (z : Fin N → ℝ) (R : ℝ)
    (i : Fin N) : Signal d := height σ R (z i) • e i

/-- The paper's condition on incompatible leading centers. -/
def CloseOrthogonal (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ) : Prop :=
  ∀ i j, i ≠ j → dist (signalRadius σ • e i) (signalRadius σ • e j) < 2 →
    D.projector i * D.projector j = 0

/-- The competitor can precede the true label, including a distance tie. -/
def nearerPair (c c' : Signal d) : Set (Signal d) :=
  {x | dist (c + x) c' ≤ dist (c + x) c}

private theorem height_pos_eventually {σ : ℝ} (hσ : 1 / 2 < σ) (z : ℝ) :
    ∀ᶠ R in atTop, 0 < height σ R z := by
  have ha : 0 < signalRadius σ := (by norm_num : (0 : ℝ) < 2).trans (signalRadius_gt_two hσ)
  filter_upwards [(plateau_height_limit σ z).eventually (Ioi_mem_nhds ha),
    eventually_gt_atTop (0 : ℝ)] with R hR hR'
  exact (div_pos_iff_of_pos_right hR').mp hR

/-- With unit directions, raising either radius from a common lower bound
does not reduce the chord below the chord at the common radius. -/
theorem chord_le_of_min_height {e f : Signal d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {a b h : ℝ} (hh : 0 ≤ h) (ha : h ≤ a) (hb : h ≤ b) :
    h * ‖f - e‖ ≤ ‖b • f - a • e‖ := by
  have ha₀ : 0 ≤ a := hh.trans ha
  have hb₀ : 0 ≤ b := hh.trans hb
  have hsq : ‖b • f - a • e‖ ^ 2 = (b - a) ^ 2 + (a * b) * ‖f - e‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real f e, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hb₀, abs_of_nonneg ha₀, hf, he]
    simp only [mul_one, one_pow, real_inner_smul_left, real_inner_smul_right]
    ring
  apply (sq_le_sq₀ (mul_nonneg hh (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, hsq]
  have hp : h ^ 2 ≤ a * b := by
    rw [pow_two]
    exact mul_le_mul ha hb hh ha₀
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The Gaussian rejection estimate with unequal label heights. The
separation hypothesis includes equality at distance two. -/
theorem skipped_pair_limit_unequal {σ : ℝ} (hσ : 1 / 2 < σ) {e f : Signal d}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (z z' : ℝ)
    (hd : 2 ≤ dist (signalRadius σ • e) (signalRadius σ • f)) :
    Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real
      (nearerPair (height σ R z • e) (height σ R z' • f)) / tariff R) atTop (𝓝 0) := by
  have ha : 0 < signalRadius σ := (by norm_num : (0 : ℝ) < 2).trans (signalRadius_gt_two hσ)
  have hdist : 2 ≤ signalRadius σ * ‖f - e‖ := by
    simpa only [dist_comm (signalRadius σ • e) (signalRadius σ • f), dist_eq_norm, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha] using hd
  refine squeeze_zero' (Eventually.of_forall fun R =>
    div_nonneg (mul_nonneg (sq_nonneg R) measureReal_nonneg) (Real.exp_pos _).le) ?_
    (critical_miss_limit hσ (min z z') he)
  filter_upwards [eventually_gt_atTop (0 : ℝ), height_pos_eventually hσ (min z z')] with R hR hH
  let c := height σ R z • e
  let c' := height σ R z' • f
  let H := height σ R (min z z')
  have hmin (s : ℝ) (hs : min z z' ≤ s) : H ≤ height σ R s := by
    unfold H height
    linarith only [div_le_div_of_nonneg_right hs hR.le]
  have hc : H * ‖f - e‖ ≤ ‖c' - c‖ :=
    chord_le_of_min_height he hf hH.le (hmin z (min_le_left _ _)) (hmin z' (min_le_right _ _))
  have hhalf : skipCut σ (min z z') R ≤ ‖c' - c‖ / 2 := by
    unfold skipCut
    apply (div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 2)).2
    nlinarith only [mul_le_mul_of_nonneg_left hdist hH.le,
      mul_le_mul_of_nonneg_left hc ha.le]
  have hnorm : 0 < ‖c' - c‖ := by
    have hK : 0 < skipCut σ (min z z') R := div_pos hH ha
    linarith
  have hcne : c ≠ c' := fun h => by simp [h] at hnorm
  let u := ‖c' - c‖⁻¹ • (c' - c)
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖c' - c‖⁻¹ • (c' - c) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have hsub : nearerPair c c' ⊆ {x | skipCut σ (min z z') R ≤ projection 1 u x} := by
    intro x hx
    have h := bisector_projection (show (0 : ℝ) < 1 by norm_num) hcne x (by simpa [nearerPair] using hx)
    exact hhalf.trans (by simpa only [one_mul] using h)
  have hrot :
      (sourceLaw d 1).real {x | skipCut σ (min z z') R ≤ projection 1 u x} =
      (sourceLaw d 1).real {x | skipCut σ (min z z') R ≤ projection 1 e x} := by
    rw [unit_projection_tail_integral hu _ hR, unit_projection_tail_integral he _ hR]
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq hrot

/-- Noise realizations that omit the transmitted label from the measured
offer set. -/
def missEvent (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ) (z : Fin N → ℝ)
    (r R : ℝ) (i : Fin N) : Set (Signal d) :=
  {x | i ∉ (nearestOffers D (centers e σ z R) (r * R)).labels (centers e σ z R i + x)}

theorem missEvent_measurable (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (z : Fin N → ℝ) (r R : ℝ) (i : Fin N) :
    MeasurableSet (missEvent D e σ z r R i) := by
  let o := nearestOffers D (centers e σ z R) (r * R)
  exact (o.measurable_labels.comp (show Measurable (fun x => centers e σ z R i + x) by fun_prop))
    (Set.to_countable {s | i ∉ s}).measurableSet

theorem missEvent_probability_limit (D : SteeringData n N) (e : Fin N → Signal d)
    {σ r : ℝ} (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ j, ‖e j‖ = 1)
    (hclose : CloseOrthogonal D e σ) (z : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (missEvent D e σ z r R i) / tariff R)
      atTop (𝓝 0) := by
  classical
  let S := Finset.univ.filter (fun j : Fin N => j ≠ i ∧ D.projector i * D.projector j ≠ 0)
  let A (j : Fin N) (R : ℝ) := nearerPair (centers e σ z R i) (centers e σ z R j)
  let B (R : ℝ) := ⋃ j ∈ S, A j R
  have hB : Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (B R) / tariff R) atTop (𝓝 0) := by
    apply finite_miss_union (s := S) A B (Eventually.of_forall fun _ => Set.Subset.rfl)
    intro j hj
    obtain ⟨hne, hprod⟩ := (Finset.mem_filter.mp hj).2
    have hd : 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j) :=
      le_of_not_gt (fun h => hprod (hclose i j hne.symm h))
    exact skipped_pair_limit_unequal hσ (he i) (he j) (z i) (z j) hd
  have h := (radial_miss_limit d hr).add hB
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun R =>
    div_nonneg (mul_nonneg (sq_nonneg R) measureReal_nonneg) (Real.exp_pos _).le) ?_ h
  filter_upwards with R
  have hsub : missEvent D e σ z r R i ⊆ {x | r * R ≤ ‖x‖} ∪ B R := by
    intro x hx
    rcases nearestOffers_missed D (centers e σ z R) (r * R) hx with hrad |
      ⟨j, _, hne, horder, hprod⟩
    · exact Or.inl (by simpa only [dist_eq_norm, add_sub_cancel_left, mem_ofPred_eq] using hrad)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hprod⟩, horder⟩)
  rw [← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)) (sq_nonneg _)) (Real.exp_pos _).le

theorem missEvent_moment_limit (D : SteeringData n N) (e : Fin N → Signal d)
    {σ r : ℝ} (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ j, ‖e j‖ = 1)
    (hclose : CloseOrthogonal D e σ) (z : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun R => (∫ x in missEvent D e σ z r R i, R ^ 2 + ‖x‖ ^ 2 ∂sourceLaw d 1) /
      tariff R) atTop (𝓝 0) := by
  have h := missEvent_probability_limit D e hσ hr he hclose z i
  have hz := h.add (negligible_noise_moment _ h)
  rw [add_zero] at hz
  apply hz.congr
  intro R
  rw [integral_add (integrable_const _) (source_square_integrable d 1).restrict,
    setIntegral_const, smul_eq_mul, add_div, mul_comm (R ^ 2)]

#print axioms skipped_pair_limit_unequal
#print axioms missEvent_measurable
#print axioms missEvent_probability_limit
#print axioms missEvent_moment_limit

end Journal.GeneralRate
