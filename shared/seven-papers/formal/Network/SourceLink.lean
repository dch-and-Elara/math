import Network.SourceFano
import Network.SourceLinkQuantizer

namespace Network.Source
open MeasureTheory Filter Finset
open scoped ENNReal

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {d b : ℕ}

/-- The square of the single-link RMS, for the actual, unquantized output. -/
noncomputable def linkMSE (μ : Measure ℝ) (Y : Block d → Block d) : ℝ≥0∞ :=
  (d : ℝ≥0∞)⁻¹ * ∫⁻ x, ∑ i, ENNReal.ofReal ((Y x i - x i)^2) ∂scalarBlock μ d

theorem link_risk (hμ : μ Kᶜ = 0) (j : ℕ) (hd : 0 < d)
    {Y : Block d → Block d} (hY : Measurable Y)
    (Z : Block d → Block d)
    (hZ : Measurable (fun x i => readAtom T j (Z x i)))
    (hclose : ∀ x, (∀ i, x i ∈ K) → dist (Z x) (Y x) ≤ atomGap T j / 4) :
    ENNReal.ofReal (labelRisk T (j := j) μ (fun x i => readAtom T j (Z x i))) ≤
      ENNReal.ofReal ((4 / atomGap T j)^2) * linkMSE μ Y := by
  let ν := scalarBlock μ d
  let A (i : Fin d) := {x | readAtom T j (Z x i) ≠ T.label j (x i)}
  let R := ENNReal.ofReal ((4 / atomGap T j)^2)
  let f (i : Fin d) (x : Block d) := ENNReal.ofReal ((Y x i - x i)^2)
  have hf (i : Fin d) : Measurable (f i) :=
    ((((measurable_pi_apply i).comp hY).sub (measurable_pi_apply i)).pow_const _).ennreal_ofReal
  have ha : ∀ᵐ x ∂ν, ∀ i, x i ∈ K := by
    have hh : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
    exact ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae hh
  have hle (i : Fin d) : ν (A i) ≤ R * ∫⁻ x, f i x ∂ν := by
    rw [← setLIntegral_one,← lintegral_const_mul _ (hf i)]
    refine (lintegral_mono_ae (μ := ν.restrict (A i)) ?_).trans (setLIntegral_le_lintegral _ _)
    have hA : MeasurableSet (A i) := (measurableSet_eq_fun
      ((measurable_pi_apply i).comp hZ)
      ((T.measurable_label j).comp (measurable_pi_apply i))).compl
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem hA] with x hx hxi
    have hne : (readAtom T j (Z x i)).val ≠ (T.label j (x i)).val :=
      fun he => hxi (Fin.ext he)
    have hm := readAtom_miss T (j := j) (hx i) ((dist_le_pi_dist _ _ i).trans (hclose x hx))
    rw [ite_eq_right hne] at hm
    exact hm
  change ENNReal.ofReal ((∑ i, ν.real (A i)) / d) ≤
    R * ((d : ℝ≥0∞)⁻¹ * ∫⁻ x, ∑ i, f i x ∂ν)
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hd),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),
    ENNReal.div_eq_inv_mul,mul_left_comm R,lintegral_finsetSum _ (fun i _ => hf i),mul_sum (a := R)]
  apply mul_le_mul_right
  apply sum_le_sum
  intro i _
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hle i

set_option maxHeartbeats 1200000 in
/-- 607 §3.3. For every window the same actual error probability occurs
    in the entropy inequality and the MSE bound. The message depends on
    the true parent vector, which is also supplied to the reader. -/
theorem single_link_window (hμ : μ Kᶜ = 0) (l m : ℕ) (hd : 0 < d)
    {E : Block d → Block b} {D : Block b → Block d}
    {u v : NNReal} (hE : LipschitzWith u E) (hD : LipschitzWith v D) (hv : 0 < v) :
    ∃ (Q : ℕ) (wire : Block d → Digits Q b)
      (read : (Fin d → Fin (T.size l)) × Digits Q b → Fin d → Fin (T.size (l+m))),
      let p := labelRisk T (j := l+m) μ (fun x => read (wordLabel (T.label l) x,wire x))
      0 < Q ∧ (Q:ℝ) ≤ 1 + wireConstant T * u * v * (1/T.lambda)^m ∧ Measurable wire ∧
      0 ≤ p ∧ p ≤ 1 ∧
      ENNReal.ofReal p ≤ ENNReal.ofReal ((4 / atomGap T (l+m))^2) * linkMSE μ (D ∘ E) ∧
      windowEntropy T μ l m ≤
        (b : ℝ)/d * Real.logb 2 (1 + wireConstant T * u * v * (1/T.lambda)^m) +
        binaryEntropy p + p * m * Real.logb 2 T.branching := by
  obtain ⟨Q,w,z,hQ,hb,hw,hz⟩ := link_quantize T l m hE hD hv
  let read := fun x i => readAtom T (l+m) (z x i)
  obtain ⟨hp,hp',hle⟩ := link_fano T hμ l m hd hQ hw read
  refine ⟨Q,w,read,hQ,hb,hw,hp,hp',?_,?_⟩
  · exact link_risk T hμ (l+m) hd (hD.continuous.measurable.comp hE.continuous.measurable)
      (fun x => z (wordLabel (T.label l) x,w x))
      ((measurable_of_finite read).comp
        ((measurable_wordLabel (T.measurable_label l)).prodMk hw)) hz
  · exact hle.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hQ) hb) (by positivity))
      le_rfl) le_rfl)

#print axioms Network.Source.single_link_window
end Network.Source
