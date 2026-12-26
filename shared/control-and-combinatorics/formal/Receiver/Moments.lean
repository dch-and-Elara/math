import Receiver.CellPolicy

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem gaussian_sq_integrable :
    Integrable (fun x : ℝ => x ^ 2 * gaussianPDFReal 0 1 x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ) / 2) (s := 2)
    (by norm_num) (by norm_num)
  convert h.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ext x
  simp [gaussianPDFReal]
  ring_nf

private theorem noise_secondMoment_finite (d : ℕ) :
    (∫⁻ n : Signal d, ENNReal.ofReal (‖n‖ ^ 2) * noiseLikelihood n) < ⊤ := by
  let pdf := gaussianPDFReal 0 1
  have hpdf (x : ℝ) : 0 ≤ pdf x := gaussianPDFReal_nonneg 0 1 x
  have hmap := PiLp.volume_preserving_toLp (Fin d)
  have hm : Measurable (fun n : Signal d => ENNReal.ofReal (‖n‖ ^ 2) * noiseLikelihood n) :=
    (by fun_prop : Measurable (fun n : Signal d => ENNReal.ofReal (‖n‖ ^ 2))).mul
      (noiseLikelihood_measurable d)
  rw [← hmap.map_eq, lintegral_map hm hmap.measurable]
  simp_rw [noiseLikelihood_toLp, ← ENNReal.ofReal_mul (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  change (∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((∑ i, x i ^ 2) * ∏ i, pdf (x i))) < ⊤
  have hint (j : Fin d) : Integrable (fun x : Fin d → ℝ => x j ^ 2 * ∏ i, pdf (x i)) := by
    classical
    let f (i : Fin d) (x : ℝ) := (if i = j then x ^ 2 else 1) * pdf x
    have hf (i : Fin d) : Integrable (f i) := by
      by_cases hij : i = j
      · simpa [f, hij, pdf] using gaussian_sq_integrable
      · simpa [f, hij, pdf] using integrable_gaussianPDFReal 0 1
    convert Integrable.fintype_prod hf using 1
    ext x
    change x j ^ 2 * (∏ i, pdf (x i)) = ∏ i, (if i = j then x i ^ 2 else 1) * pdf (x i)
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have ht : Integrable (fun x : Fin d → ℝ => (∑ i, x i ^ 2) * ∏ i, pdf (x i)) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => hint i)
  rw [← ofReal_integral_eq_lintegral_ofReal ht]
  · exact ENNReal.ofReal_lt_top
  · exact ae_of_all _ (fun _ => mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.prod_nonneg (fun _ _ => hpdf _)))

private theorem actual_noise_moment {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) :
    (∫⁻ z, ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2) ∂actualLaw σ p) < ⊤ := by
  let f : (Signal d × Signal d) × Signal d → ℝ≥0∞ := fun a => ENNReal.ofReal (‖a.2‖ ^ 2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (∫⁻ z, f ((z.1.1, z.2.1), z.1.2 - z.2.1) ∂actualLaw σ p) < ⊤
  rw [actualLaw_lintegral_sender_noise σ p hf]
  simpa [f] using noise_secondMoment_finite d

/-- Linear growth in the local observations makes the actual Born policy
admissible for the Gaussian value, without any uniform bound on the observations. -/
theorem finiteMoments_of_growth {d : ℕ} (σ : ℝ) (sender : Sender d)
    (offers : OfferSchedule (Signal d)) (receiver : LocalActions d)
    {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ u x, ‖sender.action u x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2))
    (hV : ∀ v y, ‖receiver.action v y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)) :
    FiniteActionMoments σ (policy sender offers receiver).toNonSignaling := by
  let p := (policy sender offers receiver).toNonSignaling
  let K := C * (2 * C + 4)
  have hK : 0 ≤ K := by unfold K; positivity
  let f : Transcript d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2)
  let g : Transcript d → ℝ≥0∞ := fun z => ENNReal.ofReal K *
    (1 + ENNReal.ofReal (‖z.1.1‖ ^ 2) + ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hxs : Measurable (fun z : Transcript d => ENNReal.ofReal (‖z.1.1‖ ^ 2)) := by fun_prop
  have hns : Measurable (fun z : Transcript d => ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2)) := by fun_prop
  have hg : Measurable g := measurable_const.mul ((measurable_const.add hxs).add hns)
  change (∫⁻ z, f z ∂actualLaw σ p) < ⊤
  have hdom : (∫⁻ z, f z ∂actualLaw σ p) ≤ ∫⁻ z, g z ∂actualLaw σ p := by
    dsimp only [p]
    rw [Journal.Receiver.actualLaw_lintegral σ sender offers receiver hf,
      Journal.Receiver.actualLaw_lintegral σ sender offers receiver hg]
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro y
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply mul_le_mul_of_nonneg_left _ zero_le
    let u := sender.action i x
    let v := receiver.action j y
    let T := 1 + ‖x‖ ^ 2 + ‖y - u‖ ^ 2
    have hT : 1 ≤ T := by unfold T; nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y - u‖]
    have hy : ‖y‖ ≤ ‖u‖ + ‖y - u‖ := by
      convert norm_add_le u (y - u) using 2
      abel
    have hysq : ‖y‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖y - u‖ ^ 2 := by
      have he := (sq_le_sq₀ (norm_nonneg y) (by positivity : 0 ≤ ‖u‖ + ‖y - u‖)).mpr hy
      nlinarith [sq_nonneg (‖u‖ - ‖y - u‖)]
    have hu : ‖u‖ ^ 2 ≤ C * T := (hU i x).trans (mul_le_mul_of_nonneg_left (by simp [T]) hC)
    have hyt : ‖y‖ ^ 2 ≤ (2 * C + 2) * T := by
      nlinarith only [hysq, hu, show ‖y - u‖ ^ 2 ≤ T by unfold T; nlinarith [sq_nonneg ‖x‖]]
    have hv : ‖v‖ ^ 2 ≤ C * (1 + (2 * C + 2) * T) :=
      (hV j y).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    have hbound : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ K * T := by
      unfold K
      nlinarith only [hu, hv, mul_nonneg hC (sub_nonneg.mpr hT)]
    change ENNReal.ofReal (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ENNReal.ofReal K *
      (1 + ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal (‖y - u‖ ^ 2))
    have ht : ENNReal.ofReal T = 1 + ENNReal.ofReal (‖x‖ ^ 2) +
        ENNReal.ofReal (‖y - u‖ ^ 2) := by
      unfold T
      rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _), ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ENNReal.ofReal_one]
    rw [← ht, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal hbound
  apply lt_of_le_of_lt hdom
  dsimp only [g]
  have hx1 : Measurable (fun z : Transcript d => (1 : ℝ≥0∞) + ENNReal.ofReal (‖z.1.1‖ ^ 2)) :=
    measurable_const.add hxs
  have hxN : Measurable (fun z : Transcript d => (1 : ℝ≥0∞) + ENNReal.ofReal (‖z.1.1‖ ^ 2) +
      ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2)) := hx1.add hns
  rw [lintegral_const_mul _ hxN,
    lintegral_add_left hx1, lintegral_add_left (measurable_const (a := (1 : ℝ≥0∞))),
    lintegral_one, measure_univ, actualLaw_source_secondMoment]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      source_secondMoment_finite d σ⟩, actual_noise_moment σ p⟩)

#print axioms finiteMoments_of_growth

end Journal.Receiver
