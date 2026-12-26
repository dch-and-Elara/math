
import Gaussian.FiniteQuantumModel
import Gaussian.PhysicalLaw
import Gaussian.AffineBaseline

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Integration against the physical law of a deterministic policy. -/
theorem DeterministicPolicy.actualLaw_lintegral {d : ℕ} (p : DeterministicPolicy d) (σ : ℝ)
    {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂actualLaw σ p.toNonSignaling) =
      ∫⁻ x, ∫⁻ y, noiseLikelihood (y - p.sender x) *
        f ((x, y), (p.sender x, p.receiver y)) ∂volume ∂sourceLaw d σ := by
  let l : Transcript d → ℝ≥0∞ := fun s => noiseLikelihood (s.1.2 - s.2.1)
  have hl : Measurable l := (noiseLikelihood_measurable d).comp (by fun_prop)
  unfold actualLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hl hf,
    Measure.lintegral_compProd (hl.mul hf),
    lintegral_prod _ (((hl.mul hf).lintegral_kernel_prod_right'
      (κ := p.toNonSignaling.joint)).aemeasurable)]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  change (∫⁻ uv, l ((x, y), uv) * f ((x, y), uv)
    ∂Measure.dirac (p.sender x, p.receiver y)) = _
  rw [lintegral_dirac]

/-- The given Gaussian source has a finite second moment, including the
degenerate variance-zero case. -/
theorem source_secondMoment_finite (d : ℕ) (σ : ℝ) :
    (∫⁻ x : Signal d, ENNReal.ofReal (‖x‖ ^ 2) ∂sourceLaw d σ) < ⊤ := by
  have hLp : MemLp (id : Signal d → Signal d) 2 (sourceLaw d σ) := by
    unfold sourceLaw
    apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
    exact IsGaussian.memLp_two_id.const_smul σ
  have hInt : Integrable (fun x : Signal d => ‖x‖ ^ 2) (sourceLaw d σ) :=
    hLp.integrable_norm_pow (by decide)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Reweighting by the Gaussian observation likelihood preserves the source
second moment, for every static nonsignaling strategy. -/
theorem actualLaw_source_secondMoment {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) :
    (∫⁻ s, ENNReal.ofReal (‖s.1.1‖ ^ 2) ∂actualLaw σ p) =
      ∫⁻ x : Signal d, ENNReal.ofReal (‖x‖ ^ 2) ∂sourceLaw d σ := by
  let f : (Signal d × Signal d) × Signal d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (‖z.1.1‖ ^ 2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have he := actualLaw_lintegral_sender_noise (d := d) σ p (f := f) hf
  have hn (x : Signal d) :
      (∫⁻ v : Signal d, ENNReal.ofReal (‖x‖ ^ 2) * noiseLikelihood v) =
        ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [lintegral_const_mul _ (noiseLikelihood_measurable d),
      noiseLikelihood_integrates_to_one, mul_one]
  change (∫⁻ s, ENNReal.ofReal (‖s.1.1‖ ^ 2) ∂actualLaw σ p) =
    (∫⁻ x : Signal d, ENNReal.ofReal (‖x‖ ^ 2) ∂sourceLaw d σ)
  rw [he]
  apply lintegral_congr
  intro x
  change (∫⁻ _u, ∫⁻ v : Signal d, ENNReal.ofReal (‖x‖ ^ 2) * noiseLikelihood v
    ∂volume ∂p.senderMarginal x) = _
  simp_rw [hn]
  simp

private theorem norm_sub_sq_le_two {d : ℕ} (u x : Signal d) :
    ‖u - x‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖x‖ ^ 2) := by
  calc
    _ ≤ (‖u‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖u‖ - ‖x‖)]

/-- Every policy with the action moments required by the original model has
finite quadratic cost. -/
theorem policyCost_finite_of_moments {d : ℕ} {σ t : ℝ} {p : NonSignalingPolicy d}
    (hm : FiniteActionMoments σ p) : policyCost σ t p < ⊤ := by
  let M : Measure (Transcript d) := actualLaw σ p
  let L : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2)
  let X : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.1.1‖ ^ 2)
  let a : ℝ≥0∞ := ENNReal.ofReal t
  have hL : Measurable L := by dsimp [L]; fun_prop
  have hX : Measurable X := by dsimp [X]; fun_prop
  have hLfin : (∫⁻ s, L s ∂M) < ⊤ := hm
  have hXfin : (∫⁻ s, X s ∂M) < ⊤ := by
    dsimp [M, X]
    rw [actualLaw_source_secondMoment]
    exact source_secondMoment_finite d σ
  have hpoint (s : Transcript d) :
      a * ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) +
        ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ≤
      (a * 2 + 2) * L s + a * 2 * X s := by
    have he : ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) ≤ 2 * (L s + X s) := by
      dsimp [L, X]
      calc
        _ ≤ ENNReal.ofReal (2 * (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2 + ‖s.1.1‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal (by
            linarith [norm_sub_sq_le_two s.2.1 s.1.1, sq_nonneg ‖s.2.2‖])
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (by positivity) (by positivity)]
    have hr : ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ≤ 2 * L s := by
      dsimp [L]
      calc
        _ ≤ ENNReal.ofReal (2 * (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal (norm_sub_sq_le_two _ _)
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc
      _ ≤ a * (2 * (L s + X s)) + 2 * L s :=
        add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) hr
      _ = _ := by ring
  have hbound : (∫⁻ s, (a * 2 + 2) * L s + a * 2 * X s ∂M) < ⊤ := by
    have hML : Measurable (fun s => (a * 2 + 2) * L s) := measurable_const.mul hL
    rw [lintegral_add_left hML,
      lintegral_const_mul _ hL, lintegral_const_mul _ hX]
    have ha : a < ⊤ := ENNReal.ofReal_lt_top
    have htwo : (2 : ℝ≥0∞) < ⊤ := by norm_num
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ha htwo, htwo⟩) hLfin,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ha htwo) hXfin⟩
  exact (lintegral_mono hpoint).trans_lt hbound

/-- Always sending and estimating zero is admissible at every source scale. -/
def zeroDeterministicPolicy (d : ℕ) : DeterministicPolicy d :=
  ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const⟩

theorem zeroDeterministicPolicy_moments (d : ℕ) (σ : ℝ) :
    FiniteActionMoments σ (zeroDeterministicPolicy d).toNonSignaling := by
  unfold FiniteActionMoments
  rw [DeterministicPolicy.actualLaw_lintegral _ _ (by fun_prop)]
  simp [zeroDeterministicPolicy]

theorem deterministicValue_lt_top (d : ℕ) (σ t : ℝ) : deterministicValue d σ t < ⊤ := by
  let p : {p : DeterministicPolicy d // FiniteActionMoments σ p.toNonSignaling} :=
    ⟨zeroDeterministicPolicy d, zeroDeterministicPolicy_moments d σ⟩
  have hp : deterministicValue d σ t ≤ policyCost σ t p.1.toNonSignaling :=
    iInf_le (fun r : {r : DeterministicPolicy d // FiniteActionMoments σ r.toNonSignaling} =>
      policyCost σ t r.1.toNonSignaling) p
  exact hp.trans_lt (policyCost_finite_of_moments p.2)

theorem quantumValue_lt_top (d : ℕ) (σ t : ℝ) : quantumValue d σ t < ⊤ :=
  (quantumValue_le_deterministicValue d σ t).trans_lt (deterministicValue_lt_top d σ t)

theorem nonsignalingValue_lt_top (d : ℕ) (σ t : ℝ) : nonsignalingValue d σ t < ⊤ :=
  (nonsignalingValue_le_quantumValue d σ t).trans_lt (quantumValue_lt_top d σ t)

/-- Finite costs, with their real-valued ordering. -/
theorem real_values_nonnegative_ordered (d : ℕ) (σ t : ℝ) :
    0 ≤ (nonsignalingValue d σ t).toReal ∧
      (nonsignalingValue d σ t).toReal ≤ (quantumValue d σ t).toReal ∧
        (quantumValue d σ t).toReal ≤ (deterministicValue d σ t).toReal :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_mono (quantumValue_lt_top d σ t).ne (nonsignalingValue_le_quantumValue d σ t),
    ENNReal.toReal_mono (deterministicValue_lt_top d σ t).ne (quantumValue_le_deterministicValue d σ t)⟩

#print axioms DeterministicPolicy.actualLaw_lintegral
#print axioms policyCost_finite_of_moments
#print axioms nonsignalingValue_lt_top
#print axioms quantumValue_lt_top
#print axioms deterministicValue_lt_top
#print axioms real_values_nonnegative_ordered

end Journal.Gaussian
