import Network.FormatPureRMSEquality
import Network.FormatSignedFloor

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ}

private def formatPureChange (g h : ℝ → ℝ) (f : Analog G d b) : Analog G d b := fun v z =>
  let w := f v (fun i k => g (z.1 i k),z.2)
  if (G.demand v).isSome then fun k => h (w k) else w

private theorem format_pure_change_run (g h : ℝ → ℝ) (f : Analog G d b) (x : Source d) (v : Fin n) :
    run G (formatPureChange g h f) x v =
      let w := run G f (fun i k => g (x i k)) v
      if (G.demand v).isSome then fun k => h (w k) else w := by
  rw [run_ports G (formatPureChange g h f),run_ports G f]
  have hw (j : G.incoming v) : run G (formatPureChange g h f) x j =
      run G f (fun i k => g (x i k)) j := by
    rw [format_pure_change_run g h f x j.val]
    simp [G.incomingWire v j.val j.property]
  simp only [formatPureChange,ports,hw]
termination_by v.val
decreasing_by exact G.earlier v j.val j.property

private theorem format_pure_change_admissible (P : FormatPureSources G) {g h : ℝ → ℝ}
    {gL hL : NNReal} (hg : LipschitzWith gL g) (hh : LipschitzWith hL h)
    {R : ℝ} {L : Fin n → NNReal} (f : Analog G d b) (hf : FormatPureAdmissible P R L f) :
    FormatPureAdmissible P R (fun v => if (G.demand v).isSome then hL*L v else L v)
      (formatPureChange g h f) := by
  constructor
  · intro v hv
    have hwire := P.wire v hv
    have hm : Measurable (fun z : Inputs G (fun i => Block (d i))
        (fun j => Block (outputDim G d b j)) v => ((fun i k => g (z.1 i k)),z.2)) :=
      (Measurable.of_eval fun i => Measurable.of_eval fun k => hg.continuous.measurable.comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd
    have he : formatPureChange g h f v = fun z => f v (fun i k => g (z.1 i k),z.2) := by
      funext z; simp [formatPureChange,hwire]
    rw [he]
    exact ⟨(hf.1 v hv).1.comp hm,fun z => (hf.1 v hv).2 (fun i k => g (z.1 i k),z.2)⟩
  · intro v hv
    have hem (z : Inputs G (fun i => Block (d i)) (fun j => Block (outputDim G d b j)) v) :
        ((fun i k => g (z.1 i k)),z.2) = z := by
      apply Prod.ext
      · funext i
        exact (Finset.notMem_empty i.val (P.noRaw v hv ▸ i.property)).elim
      · rfl
    have he : formatPureChange g h f v = fun z =>
        if (G.demand v).isSome then (fun k => h (f v z k)) else f v z := by
      funext z; simp only [formatPureChange,hem]
    rw [he]
    change LipschitzWith (if (G.demand v).isSome then hL*L v else L v)
      (fun z => if (G.demand v).isSome then (fun k => h (f v z k)) else f v z)
    by_cases hterm : (G.demand v).isSome = true
    · simp only [hterm,ite_true]
      apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (dist_pi_le_iff (by positivity)).mpr
      intro k
      exact (hh.dist_le_mul _ _).trans (by
        push_cast
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hL.coe_nonneg
        exact (dist_le_pi_dist _ _ k).trans ((hf.2 v hv).dist_le_mul _ _))
    · simpa [hterm] using hf.2 v hv

private theorem format_pure_change_mse (μ : Measure ℝ) [IsProbabilityMeasure μ] {g h : ℝ → ℝ}
    (hh : Measurable h) (hinv : Function.LeftInverse g h) {c : ℝ}
    (hc : ∀ x y, h x-h y = c*(x-y))
    (f : Analog G d b) (hf : ∀ v, Measurable (f v))
    (hfm : ∀ v, Measurable (formatPureChange g h f v)) :
    normalizedMSE G (μ.map h) (formatPureChange g h f) =
      ENNReal.ofReal (c^2) * normalizedMSE G μ f := by
  let e (x : Source d) : Source d := fun i k => h (x i k)
  have he : Measurable e := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    hh.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hmap : iidSource (μ.map h) d = (iidSource μ d).map e := by
    unfold iidSource
    rw [Measure.pi_map_pi (f := fun (i : Fin s) (v : Block (d i)) k => h (v k))
      (fun _ => (Measurable.of_eval fun k => hh.comp (measurable_pi_apply k)).aemeasurable)]
    congr 1
    funext i
    exact (Measure.pi_map_pi (fun _ => hh.aemeasurable)).symm
  rw [normalizedMSE,hmap,lintegral_map (format_pure_loss_measurable _ hfm) he,
    normalizedMSE,← lintegral_const_mul _ (format_pure_loss_measurable f hf)]
  apply lintegral_congr
  intro x
  have hr (v : DemandGate G) (k : Fin (outputDim G d b v)) :
      run G (formatPureChange g h f) (e x) v k = h (run G f x v k) := by
    rw [format_pure_change_run]
    simp [e, hinv _, demandGroup_spec G v]
  have hw (v : DemandGate G) (k : Fin (outputDim G d b v)) :
      wanted G (demandGroup_spec G v) (e x) k = h (wanted G (demandGroup_spec G v) x k) := rfl
  simp only [normalizedSquareError,hr,hw,hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg c),
    ← Finset.mul_sum,mul_left_comm]

/-- An affine change of source units preserves every actual limiting rate.
    Only terminal outputs are rescaled, so relay gains stay the same. -/
theorem format_pure_change_limits (P : FormatPureSources G) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g h : ℝ → ℝ} {gL hL : NNReal} (hg : LipschitzWith gL g) (hh : LipschitzWith hL h)
    (hinv : Function.LeftInverse g h) {c : ℝ} (hc : ∀ x y, h x-h y = c*(x-y)) :
    FormatPureRMSLimits P μ ⊆ FormatPureRMSLimits P (μ.map h) := by
  rintro r ⟨d,b,N,R,L,f,hR,hN,hNt,hf,hm,hr⟩
  let F (k : ℕ) := formatPureChange g h (f k)
  have hF (k : ℕ) := format_pure_change_admissible P hg hh (f k) (hf k)
  refine ⟨d,b,N,R,_,F,hR,hN,hNt,hF,?_,hr⟩
  have ht := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (c^2)))
    (Or.inr (by simp : (0:ℝ≥0∞) ≠ ∞)) hm (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  apply ht.congr
  intro k
  exact (format_pure_change_mse μ hh.continuous.measurable hinv hc (f k)
    (format_pure_all_measurable P _ (hf k)) (format_pure_all_measurable P _ (hF k))).symm

private theorem format_pure_affine_lipschitz (l : ℝ) (w : NNReal) :
    LipschitzWith w (fun x : ℝ => l+(w:ℝ)*x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show l+(w:ℝ)*x - (l+(w:ℝ)*y) = (w:ℝ)*(x-y) by ring,abs_mul,abs_of_nonneg w.coe_nonneg]

/-- Positive-dimensional compact scalar laws may be used in their actual
    coordinates, with the signed floor entropy from the original interval. -/
theorem format_pure_affine_RMS_region (P : FormatPureSources G) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (hα : 0 < formatUpperInfoDimension μ)
    (l : ℝ) (w : NNReal) (hw : 0 < w) :
    let ν := μ.map (fun x => l+(w:ℝ)*x)
    FormatPureRMSRegion P ν = (scaleSource G (formatIntervalUpperInfoDimension ν l w)) ⁻¹'
      DiscreteVanishingRegion G := by
  let h (x : ℝ) := l+(w:ℝ)*x
  let g (x : ℝ) := -(l/(w:ℝ))+((w⁻¹:NNReal):ℝ)*x
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hh : LipschitzWith w h := format_pure_affine_lipschitz _ _
  have hg : LipschitzWith w⁻¹ g := format_pure_affine_lipschitz _ _
  have hgh : Function.LeftInverse g h := by intro x; dsimp [g,h]; field_simp; ring
  have hhg : Function.LeftInverse h g := by intro x; dsimp [g,h]; field_simp; ring
  have hc (x y : ℝ) : h x-h y = (w:ℝ)*(x-y) := by dsimp [h]; ring
  have gc (x y : ℝ) : g x-g y = ((w⁻¹:NNReal):ℝ)*(x-y) := by dsimp [g]; ring
  have hback : (μ.map h).map g = μ := by
    rw [Measure.map_map hg.continuous.measurable hh.continuous.measurable,
      show g ∘ h = id from funext hgh, Measure.map_id]
  have ha := format_pure_change_limits P μ hg hh hgh hc
  have hb := format_pure_change_limits P (μ.map h) hh hg hhg gc
  rw [hback] at hb
  change FormatPureRMSRegion P (μ.map h) =
    (scaleSource G (formatIntervalUpperInfoDimension (μ.map h) l w)) ⁻¹' DiscreteVanishingRegion G
  rw [format_affine_information_dimension μ hμ l hw', ← format_pure_compact_RMS_region hμ P hα]
  exact le_antisymm (closure_mono hb) (closure_mono ha)

/-- The same equality accepts the original probability law on its own
    bounded interval, including intervals with negative coordinates. -/
theorem format_pure_compact_interval_RMS_region (P : FormatPureSources G)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (l : ℝ) (w : NNReal) (hw : 0 < w)
    (hν : ν (Icc l (l+(w:ℝ)))ᶜ = 0)
    (hα : 0 < formatIntervalUpperInfoDimension ν l w) :
    FormatPureRMSRegion P ν = (scaleSource G (formatIntervalUpperInfoDimension ν l w)) ⁻¹'
      DiscreteVanishingRegion G := by
  let h (x : ℝ) := l+(w:ℝ)*x
  let g (x : ℝ) := (x-l)/(w:ℝ)
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hg : Measurable g := (measurable_id.sub_const l).div_const _
  have hh : Measurable h := measurable_const.add (measurable_const.mul measurable_id)
  let μ := ν.map g
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hμ : μ (Icc (0:ℝ) 1)ᶜ = 0 := by
    change ν.map g (Icc (0:ℝ) 1)ᶜ = 0
    rw [Measure.map_apply hg measurableSet_Icc.compl]
    apply measure_mono_null _ hν
    intro x hx he
    have hl : 0 ≤ g x := div_nonneg (sub_nonneg.mpr he.1) hw'.le
    have hu : g x ≤ 1 := (div_le_iff₀ hw').mpr (by linarith only [he.2])
    exact hx ⟨hl,hu⟩
  have hmap : μ.map h = ν := by
    change (ν.map g).map h = ν
    rw [Measure.map_map hh hg,show h ∘ g = id from funext fun x => by
      dsimp [h,g]; field_simp; ring,Measure.map_id]
  have hdim := format_affine_information_dimension μ hμ l hw'
  change formatIntervalUpperInfoDimension (μ.map h) l w = formatUpperInfoDimension μ at hdim
  rw [hmap] at hdim
  have he := format_pure_affine_RMS_region P μ hμ (hdim ▸ hα) l w hw
  change FormatPureRMSRegion P (μ.map h) = _ at he
  rwa [hmap] at he
#print axioms Network.format_pure_affine_RMS_region
#print axioms Network.format_pure_compact_interval_RMS_region

end Network
