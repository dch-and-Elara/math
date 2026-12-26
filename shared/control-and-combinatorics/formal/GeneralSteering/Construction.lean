import GeneralSteering.Policy
import GeneralSteering.Candidates
import Gaussian.NoiseLaw

namespace Journal.GeneralSteering

open Journal.Gaussian MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {d n N : ℕ}

/-- On the active branch, use the chosen center; otherwise use the affine
sender action. The source regions are represented by the measurable mode. -/
noncomputable def plateauSender (slope : ℝ) (center : Fin N → Signal d)
    (mode : Signal d → Outcome N) (hm : Measurable mode) : Sender d N where
  mode := mode
  measurable_mode := hm
  action := fun o => match o with
    | none => fun x => slope • x
    | some i => fun _ => center i
  measurable_action := by
    rintro (_ | i)
    · change Measurable (fun x : Signal d => slope • x)
      fun_prop
    · exact measurable_const

/-- The receiver's mixture rule in §3 with the actual label-dependent
activation weight and receiver marginal. -/
noncomputable def plateauReceiver (D : SteeringData n N) (slope : ℝ)
    (center : Fin N → Signal d) (mass : Fin N → ℝ)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) : LocalActions d N where
  action := fun o => match o with
    | none => fun y => slope • y
    | some i => fun y =>
      let A := offerWeight D i * p₀ y
      let B := activationWeight D i * mass i * (noiseLikelihood (y - center i)).toReal
      (A / (A + B)) • (slope • y) + (B / (A + B)) • center i
  measurable_action := by
    rintro (_ | i)
    · change Measurable (fun y : Signal d => slope • y)
      fun_prop
    · let c := center i
      have hl : Measurable (fun y : Signal d => (noiseLikelihood (y - c)).toReal) :=
        ((noiseLikelihood_measurable d).comp (measurable_id.sub measurable_const)).ennreal_toReal
      have hA : Measurable (fun y => offerWeight D i * p₀ y) := measurable_const.mul hp₀
      have hB : Measurable (fun y : Signal d =>
          activationWeight D i * mass i * (noiseLikelihood (y - c)).toReal) :=
        measurable_const.mul hl
      have hbase : Measurable (fun y : Signal d => slope • y) := by fun_prop
      have hc : Measurable (fun _ : Signal d => c) := measurable_const
      exact ((hA.div (hA.add hB)).smul hbase).add ((hB.div (hA.add hB)).smul hc)

noncomputable def plateauPolicy (D : SteeringData n N) (senderSlope receiverSlope radius : ℝ)
    (center : Fin N → Signal d) (mass : Fin N → ℝ)
    (mode : Signal d → Outcome N) (hm : Measurable mode)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) : FiniteQuantumPolicy d n :=
  policy D (plateauSender senderSlope center mode hm) (nearestOffers D center radius)
    (plateauReceiver D receiverSlope center mass p₀ hp₀)

private theorem actual_noise_moment {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) :
    (∫⁻ z, ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2) ∂actualLaw σ p) < ⊤ := by
  let g (n : Signal d) := ENNReal.ofReal (‖n‖ ^ 2)
  let f (z : (Signal d × Signal d) × Signal d) := g z.2
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hf : Measurable f := hg.comp measurable_snd
  have hn : (∫⁻ n : Signal d, g n * noiseLikelihood n) = ∫⁻ n, g n ∂sourceLaw d 1 := by
    simpa only [mul_comm] using (physical_noise_test hg).symm
  change (∫⁻ z, f ((z.1.1, z.2.1), z.1.2 - z.2.1) ∂actualLaw σ p) < ⊤
  rw [actualLaw_lintegral_sender_noise σ p hf]
  change (∫⁻ x, ∫⁻ _u, ∫⁻ n : Signal d, g n * noiseLikelihood n ∂volume
    ∂p.senderMarginal x ∂sourceLaw d σ) < ⊤
  simp only [hn, lintegral_const, measure_univ, mul_one]
  exact source_secondMoment_finite d 1

/-- Linear growth in the local observations makes the actual Born policy
admissible for the Gaussian value, without any uniform bound on the observations. -/
theorem finiteMoments_of_growth (D : SteeringData n N) (σ : ℝ) (sender : Sender d N)
    (offers : OfferSchedule D (Signal d)) (receiver : LocalActions d N)
    {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ u x, ‖sender.action u x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2))
    (hV : ∀ v y, ‖receiver.action v y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)) :
    FiniteActionMoments σ (policy D sender offers receiver).toNonSignaling := by
  let p := (policy D sender offers receiver).toNonSignaling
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
    rw [Journal.GeneralSteering.actualLaw_lintegral D σ sender offers receiver hf,
      Journal.GeneralSteering.actualLaw_lintegral D σ sender offers receiver hg]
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

/-- For positive activation weights, the offered receiver label is the
conditional outcome with probability one at the active sender mode. -/
theorem offers_hit_given_activation (D : SteeringData n N) (sender : Sender d N)
    (offers : OfferSchedule D (Signal d)) {x y : Signal d} {i : Fin N}
    (hm : sender.mode x = some i) (hi : i ∈ offers.labels y)
    (hw : 0 < activationWeight D i) :
    bornWeight D (sender.mode x) (offers.labels y) (some i) (some i) /
      (∑ v : Outcome N, bornWeight D (sender.mode x) (offers.labels y) (some i) v) = 1 := by
  rw [hm]
  exact match_given_activation D hi hw

#print axioms plateauPolicy
#print axioms finiteMoments_of_growth
#print axioms offers_hit_given_activation

end Journal.GeneralSteering
