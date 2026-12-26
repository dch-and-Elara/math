import Coarse.Noise
import Gaussian.NearGain

namespace Journal.ResidualBound

open Journal.Gaussian Journal.Comparison Journal.Coarse Journal.Posterior MeasureTheory Filter Set
open scoped Topology

variable {d : ℕ}

private theorem source_on_discarded (a h : ℝ) (I : Set (Signal d)) :
    discarded d a h ∩ (fun s : Transcript d => s.1.1) ⁻¹' I =
      senderMark ⁻¹' (discardedMark d a h ∩ Prod.fst ⁻¹' I) := by
  rw [discarded_eq_preimage]
  rfl

private theorem map_senderNoise_on_source (σ a h : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) {I : Set (Signal d)} (hI : MeasurableSet I) :
    ((law σ p c).restrict (discarded d a h ∩ (fun s : Transcript d => s.1.1) ⁻¹' I)).map (senderNoise c) =
      ((senderLaw σ p).restrict (discardedMark d a h ∩ Prod.fst ⁻¹' I)).prod (sourceLaw d 1) := by
  let S : Set (SenderMark d) := Prod.fst ⁻¹' I
  let B : Set (SenderMark d × Signal d) := S ×ˢ univ
  have hS : MeasurableSet S := hI.preimage measurable_fst
  have hB : MeasurableSet B := hS.prod MeasurableSet.univ
  have hpre : senderNoise c ⁻¹' B = (fun s : Transcript d => s.1.1) ⁻¹' I := by
    ext s
    simp [B, S, senderNoise, senderMark]
  rw [← hpre, inter_comm, ← Measure.restrict_restrict (hB.preimage (measurable_senderNoise hc)),
    ← Measure.restrict_map (measurable_senderNoise hc) hB, map_discarded_senderNoise σ a h p hc]
  change (((senderLaw σ p).restrict (discardedMark d a h)).prod (sourceLaw d 1)).restrict (S ×ˢ univ) = _
  rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hS, inter_comm]

private theorem affine_zeroResidual_eq (a b : ℝ) (s : Transcript d) :
    zeroResidual a b s = ((1 - b) * a) • s.1.1 - b • noise (affineAction a) s := by
  simp only [zeroResidual, noise, affineAction, senderMark, mul_smul, sub_smul, one_smul, smul_sub]
  abel

private theorem inner_noise_square (A b : ℝ) (x : Signal d) :
    (∫ n : Signal d, ‖A • x - b • n‖ ^ 2 ∂sourceLaw d 1) =
      A ^ 2 * ‖x‖ ^ 2 + b ^ 2 * noiseSquare d := by
  rw [sourceLaw_one_eq_std]
  simp_rw [sub_eq_add_neg, ← neg_smul, add_comm (A • x)]
  rw [stdGaussian_square_split]
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [integral_const_mul, ← sourceLaw_one_eq_std, noiseSquare, add_comm]

/-- Exact second moment on a source restriction of the discarded event.
    The sender marginal is the physical one, and the affine channel noise contributes its standard second moment. -/
theorem zeroResidual_square_on_source_eq (σ a b h : ℝ) (p : NonSignalingPolicy d)
    {I : Set (Signal d)} (hI : MeasurableSet I) :
    let E := discarded d a h ∩ (fun s : Transcript d => s.1.1) ⁻¹' I
    (∫ s in E, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) =
      ((1 - b) * a) ^ 2 * (∫ s in E, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) +
      b ^ 2 * noiseSquare d * (actualLaw σ p).real E := by
  let E := discarded d a h ∩ (fun s : Transcript d => s.1.1) ⁻¹' I
  let U := discardedMark d a h ∩ (Prod.fst : SenderMark d → Signal d) ⁻¹' I
  let ν := (senderLaw σ p).restrict U
  let A := (1 - b) * a
  let F : SenderMark d × Signal d → ℝ := fun z => ‖A • z.1.1 - b • z.2‖ ^ 2
  let G : SenderMark d → ℝ := fun m => ‖m.1‖ ^ 2
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hU : MeasurableSet U := (measurableSet_discardedMark a h).inter (hI.preimage measurable_fst)
  have hμ : ((law σ p (affineAction a)).restrict E).map (senderNoise (affineAction a)) =
      ν.prod (sourceLaw d 1) := map_senderNoise_on_source σ a h p (measurable_affineAction a) hI
  have hactual : ((actualLaw σ p).restrict E).map senderMark = ν := by
    change ((actualLaw σ p).restrict (discarded d a h ∩ _)).map senderMark = _
    rw [source_on_discarded, ← Measure.restrict_map measurable_senderMark hU,
      ← law_actual σ p, law_map_senderMark σ p measurable_snd]
  have hsource : (∫ m, G m ∂ν) = ∫ s in E, ‖s.1.1‖ ^ 2 ∂actualLaw σ p := by
    rw [← hactual, integral_map measurable_senderMark.aemeasurable hG.aestronglyMeasurable]
    rfl
  have hmass : ν.real univ = (actualLaw σ p).real E := by
    rw [← hactual]
    simp only [Measure.real, Measure.map_apply measurable_senderMark MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hx := (sender_memLp_source σ p).restrict U
  have hs := source_memLp_two d 1
  have hInt : Integrable F (ν.prod (sourceLaw d 1)) :=
    ((((hx.comp_fst _).const_smul A).sub ((hs.comp_snd _).const_smul b)).integrable_norm_pow (by decide))
  have hX : Integrable G ν := hx.integrable_norm_pow (by decide)
  change (∫ s in E, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) =
    A ^ 2 * (∫ s in E, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) + b ^ 2 * noiseSquare d * (actualLaw σ p).real E
  calc
    _ = ∫ s in E, F (senderNoise (affineAction a) s) ∂law σ p (affineAction a) := by
      apply integral_congr_ae
      exact ae_of_all _ fun s => congrArg (fun z : Signal d => ‖z‖ ^ 2) (affine_zeroResidual_eq a b s)
    _ = ∫ z, F z ∂ν.prod (sourceLaw d 1) := by
      rw [← hμ, integral_map (measurable_senderNoise (measurable_affineAction a)).aemeasurable hF.aestronglyMeasurable]
    _ = ∫ m, A ^ 2 * G m + b ^ 2 * noiseSquare d ∂ν := by
      rw [integral_prod F hInt]
      exact integral_congr_ae (ae_of_all _ fun m => inner_noise_square A b m.1)
    _ = _ := by
      rw [integral_add (hX.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, hsource, hmass, smul_eq_mul, mul_comm ((actualLaw σ p).real E)]

theorem zeroResidual_square_on_discarded_eq (σ a b h : ℝ) (p : NonSignalingPolicy d) :
    (∫ s in discarded d a h, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) =
      ((1 - b) * a) ^ 2 * (∫ s in discarded d a h, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) +
      b ^ 2 * noiseSquare d * (actualLaw σ p).real (discarded d a h) := by
  simpa only [preimage_univ, inter_univ] using
    zeroResidual_square_on_source_eq σ a b h p (I := univ) MeasurableSet.univ

/-- The source second moment on the physical discarded event, uniformly over near-optimal policies. -/
theorem actual_source_square_on_discarded_near (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ K > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      (∫ s in discarded d (affineSlope σ t) (observationScale t / 4), ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤
        K * discardedProbability σ t p * observationScale t ^ 2 := by
  obtain ⟨C, hC, hsource⟩ := actual_source_square_event_log d σ
  obtain ⟨L, hL, hlog⟩ := log_budget_uniform σ C 1 hC zero_lt_one
  obtain ⟨K, hK, hnear⟩ := near_bounds d σ γ hγ
  have htpos : ∀ᶠ t in cheapLimit, 0 < t := eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  refine ⟨L + K, add_pos hL hK, ?_⟩
  filter_upwards [hlog, hnear, htpos] with t htlog htnear ht
  intro p hp
  let D := discarded d (affineSlope σ t) (observationScale t / 4)
  let q := discardedProbability σ t p
  let R := observationScale t
  have hs := hsource p D
  change (∫ s in D, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ C * (q * Real.log (Real.exp 1 / q)) at hs
  have hl := htlog q (show 0 ≤ q from ENNReal.toReal_nonneg)
  have hr := (htnear p hp).rare
  have hr' := mul_le_mul_of_nonneg_left hr ht.le
  apply (mul_le_mul_iff_right₀ ht).mp
  have hs' := mul_le_mul_of_nonneg_right hs ht.le
  change t * (∫ s in D, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ t * ((L + K) * q * R ^ 2)
  linarith only [hl, hr', hs']

private theorem affine_coefficients (σ t : ℝ) (ht : 0 < t) :
    let a := affineSlope σ t
    let b := gain (a * σ)
    let L := 2 * (1 + 4 * σ ^ 2)
    ((1 - b) * a) ^ 2 ≤ L ^ 2 * t ^ 2 ∧ b ^ 2 ≤ (L ^ 2 * σ ^ 2) ^ 2 * t ^ 4 := by
  let a := affineSlope σ t
  let b := gain (a * σ)
  let L := 2 * (1 + 4 * σ ^ 2)
  have ha : 0 ≤ a := (affineSlope_linear_bound σ ht).1
  have haL : a ≤ L * t := (affineSlope_linear_bound σ ht).2
  have hb : 0 ≤ b := div_nonneg (sq_nonneg _) (variance_pos _).le
  have hb₁ : b ≤ 1 := (div_le_iff₀ (variance_pos _)).mpr (by unfold variance; linarith)
  have hab : (1 - b) * a ≤ a := mul_le_of_le_one_left ha (by linarith only [hb])
  have hbL : b ≤ L ^ 2 * σ ^ 2 * t ^ 2 := by
    have ha₂ := pow_le_pow_left₀ ha haL 2
    calc
      b ≤ (a * σ) ^ 2 := div_le_self (sq_nonneg _) (by unfold variance; linarith [sq_nonneg (a * σ)])
      _ = a ^ 2 * σ ^ 2 := mul_pow _ _ _
      _ ≤ (L * t) ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right ha₂ (sq_nonneg σ)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hb₁) ha) (hab.trans haL) 2).trans_eq (mul_pow _ _ _)
  · exact (pow_le_pow_left₀ hb hbL 2).trans_eq (by ring)

private theorem inner_source_square_le (σ a h r : ℝ) (p : NonSignalingPolicy d) :
    let D := discarded d a h
    let E := D ∩ {s : Transcript d | ‖s.1.1‖ ≤ r}
    (∫ s in E, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ r ^ 2 * (actualLaw σ p).real D := by
  let D := discarded d a h
  let E := D ∩ {s : Transcript d | ‖s.1.1‖ ≤ r}
  have hE : MeasurableSet E := (measurableSet_discarded a h).inter (measurableSet_le (by fun_prop) measurable_const)
  have hX : Integrable (fun s : Transcript d => ‖s.1.1‖ ^ 2) (actualLaw σ p) :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  calc
    _ ≤ ∫ _ in E, r ^ 2 ∂actualLaw σ p := setIntegral_mono_on hX.restrict (integrable_const _) hE
      (fun s hs => pow_le_pow_left₀ (norm_nonneg _) hs.2 2)
    _ = (actualLaw σ p).real E * r ^ 2 := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm ((actualLaw σ p).real E)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (sq_nonneg r)

/-- Both residual bounds with a common constant, uniform over the policy and the source cutoff. -/
theorem zeroResidual_square_near (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let b := gain (a * σ)
      let R := observationScale t
      let D := discarded d a (R / 4)
      let q := discardedProbability σ t p
      (∫ s in D, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) ≤ C * t ^ 2 * q * R ^ 2 ∧
      ∀ η : ℝ, (∫ s in D ∩ {s : Transcript d | ‖s.1.1‖ ≤ η * R},
        ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) ≤ C * (η ^ 2 + t ^ 2) * t ^ 2 * q * R ^ 2 := by
  obtain ⟨K, hK, hsource⟩ := actual_source_square_on_discarded_near d σ γ hγ
  let L := 2 * (1 + 4 * σ ^ 2)
  let N := (L ^ 2 * σ ^ 2) ^ 2 * noiseSquare d
  have hN : 0 ≤ N := mul_nonneg (sq_nonneg _) (noiseSquare_nonneg d)
  let C := 1 + L ^ 2 * (K + 1) + N
  have hC : 0 < C := by dsimp only [C]; positivity
  have htpos : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 := eventually_cheapLimit_iff.mpr
    ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  have hRpos : ∀ᶠ t in cheapLimit, 1 ≤ observationScale t :=
    Threshold.observationScale_tendsto.eventually (eventually_ge_atTop 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsource, htpos, hRpos] with t hsource ⟨ht, ht₁⟩ hR
  intro p hp
  let a := affineSlope σ t
  let b := gain (a * σ)
  let R := observationScale t
  let D := discarded d a (R / 4)
  let q := discardedProbability σ t p
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have ht₂ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht₁.le 2
  obtain ⟨ha, hb⟩ := affine_coefficients σ t ht
  have hβ : b ^ 2 * noiseSquare d ≤ N * t ^ 4 := by
    exact (mul_le_mul_of_nonneg_right hb (noiseSquare_nonneg d)).trans_eq (by dsimp only [N]; ring)
  have hsource' : (∫ s in D, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ K * q * R ^ 2 := hsource p hp
  have hC₁ : L ^ 2 * K + N ≤ C := by dsimp only [C]; linarith only [sq_nonneg L]
  have hC₂ : L ^ 2 ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg (sq_nonneg L) hK.le, hN]
  have hC₃ : N ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ K + 1 by positivity)]
  have htail : N * t ^ 4 * q ≤ N * t ^ 2 * q * R ^ 2 := by
    have hm : t ^ 2 ≤ R ^ 2 := ht₂.trans hR₂
    calc
      _ = (N * t ^ 2 * q) * t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have htail' : N * t ^ 4 * q ≤ N * t ^ 2 * t ^ 2 * q * R ^ 2 := by
    calc
      _ ≤ N * t ^ 4 * q * R ^ 2 := le_mul_of_one_le_right (by positivity) hR₂
      _ = _ := by ring
  change (∫ s in D, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) ≤ C * t ^ 2 * q * R ^ 2 ∧ _
  constructor
  · rw [zeroResidual_square_on_discarded_eq]
    have hX₀ : 0 ≤ ∫ s in D, ‖s.1.1‖ ^ 2 ∂actualLaw σ p := integral_nonneg (fun _ => sq_nonneg _)
    calc
      _ ≤ (L ^ 2 * t ^ 2) * (K * q * R ^ 2) + N * t ^ 4 * q :=
        add_le_add (mul_le_mul ha hsource' hX₀ (by positivity)) (mul_le_mul_of_nonneg_right hβ hq)
      _ ≤ (L ^ 2 * K + N) * t ^ 2 * q * R ^ 2 := by
        calc
          _ ≤ (L ^ 2 * t ^ 2) * (K * q * R ^ 2) + N * t ^ 2 * q * R ^ 2 := add_le_add le_rfl htail
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg t)) hq) (sq_nonneg R)
  · intro η
    let E := D ∩ {s : Transcript d | ‖s.1.1‖ ≤ η * R}
    have hcut : MeasurableSet {x : Signal d | ‖x‖ ≤ η * R} := measurableSet_le (by fun_prop) measurable_const
    have hsource₀ : 0 ≤ ∫ s in E, ‖s.1.1‖ ^ 2 ∂actualLaw σ p := integral_nonneg (fun _ => sq_nonneg _)
    have hX : (∫ s in E, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ (η * R) ^ 2 * q := inner_source_square_le σ a (R / 4) _ p
    have hE : (actualLaw σ p).real E ≤ q := measureReal_mono inter_subset_left
    have hE₀ : 0 ≤ (actualLaw σ p).real E := ENNReal.toReal_nonneg
    change (∫ s in E, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) ≤ _
    rw [show E = discarded d a (R / 4) ∩ (fun s : Transcript d => s.1.1) ⁻¹' {x : Signal d | ‖x‖ ≤ η * R} from rfl,
      zeroResidual_square_on_source_eq σ a b (R / 4) p hcut]
    calc
      _ ≤ (L ^ 2 * t ^ 2) * ((η * R) ^ 2 * q) + N * t ^ 4 * q :=
        add_le_add (mul_le_mul ha hX hsource₀ (by positivity)) (mul_le_mul hβ hE hE₀ (by positivity))
      _ ≤ (L ^ 2 * η ^ 2 + N * t ^ 2) * t ^ 2 * q * R ^ 2 := by
        calc
          _ ≤ (L ^ 2 * t ^ 2) * ((η * R) ^ 2 * q) + N * t ^ 2 * t ^ 2 * q * R ^ 2 := add_le_add le_rfl htail'
          _ = _ := by ring
      _ ≤ C * (η ^ 2 + t ^ 2) * t ^ 2 * q * R ^ 2 := by
        have h := add_le_add (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg η))
          (mul_le_mul_of_nonneg_right hC₃ (sq_nonneg t))
        rw [← mul_add] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (sq_nonneg t)) hq) (sq_nonneg R)

theorem zeroResidual_square_on_discarded_near (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let b := gain (a * σ)
      let R := observationScale t
      let D := discarded d a (R / 4)
      (∫ s in D, ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) ≤
        C * t ^ 2 * discardedProbability σ t p * R ^ 2 := by
  obtain ⟨C, hC, h⟩ := zeroResidual_square_near d σ γ hγ
  exact ⟨C, hC, h.mono (fun _ ht p hp => (ht p hp).1)⟩

theorem zeroResidual_square_on_inner_near (d : ℕ) (σ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let b := gain (a * σ)
      let R := observationScale t
      let D := discarded d a (R / 4)
      ∀ η : ℝ, (∫ s in D ∩ {s : Transcript d | ‖s.1.1‖ ≤ η * R},
        ‖zeroResidual a b s‖ ^ 2 ∂law σ p (affineAction a)) ≤
        C * (η ^ 2 + t ^ 2) * t ^ 2 * discardedProbability σ t p * R ^ 2 := by
  obtain ⟨C, hC, h⟩ := zeroResidual_square_near d σ γ hγ
  exact ⟨C, hC, h.mono (fun _ ht p hp => (ht p hp).2)⟩

end Journal.ResidualBound

#print axioms Journal.ResidualBound.zeroResidual_square_on_source_eq
#print axioms Journal.ResidualBound.zeroResidual_square_on_discarded_eq
#print axioms Journal.ResidualBound.actual_source_square_on_discarded_near
#print axioms Journal.ResidualBound.zeroResidual_square_near
#print axioms Journal.ResidualBound.zeroResidual_square_on_discarded_near
#print axioms Journal.ResidualBound.zeroResidual_square_on_inner_near
