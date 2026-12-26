
import Ensembles.PhysicalApproximation
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- Postprocess each outcome locally, before reapplying the channel likelihood. -/
noncomputable def NonSignalingPolicy.postprocess {d : ℕ} (p : NonSignalingPolicy d)
    (f g : Signal d → Signal d) (hf : Measurable f) (hg : Measurable g) :
    NonSignalingPolicy d where
  joint := p.joint.map (fun uv => (f uv.1, g uv.2))
  probability := Kernel.IsMarkovKernel.map _ ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd))
  sender_local := by
    intro x y y'
    have hfg : Measurable (fun uv : ActionPair d => (f uv.1, g uv.2)) :=
      (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
    rw [Kernel.map_apply _ hfg, Kernel.map_apply _ hfg, Measure.map_map measurable_fst hfg,
      Measure.map_map measurable_fst hfg]
    change (p.joint (x, y)).map (f ∘ Prod.fst) = (p.joint (x, y')).map (f ∘ Prod.fst)
    rw [← Measure.map_map hf measurable_fst, ← Measure.map_map hf measurable_fst, p.sender_local]
  receiver_local := by
    intro x x' y
    have hfg : Measurable (fun uv : ActionPair d => (f uv.1, g uv.2)) :=
      (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
    rw [Kernel.map_apply _ hfg, Kernel.map_apply _ hfg, Measure.map_map measurable_snd hfg,
      Measure.map_map measurable_snd hfg]
    change (p.joint (x, y)).map (g ∘ Prod.snd) = (p.joint (x', y)).map (g ∘ Prod.snd)
    rw [← Measure.map_map hg measurable_snd, ← Measure.map_map hg measurable_snd, p.receiver_local]

theorem NonSignalingPolicy.postprocess_joint {d : ℕ} (p : NonSignalingPolicy d)
    {f g : Signal d → Signal d} (hf : Measurable f) (hg : Measurable g) :
    (p.postprocess f g hf hg).joint = p.joint.map (fun uv => (f uv.1, g uv.2)) := rfl

attribute [local irreducible] NonSignalingPolicy.postprocess policyCost

private theorem lintegral_joint_map {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    {F : X × Z → ℝ≥0∞} (hF : Measurable F) {u : Y → Z} (hu : Measurable u) :
    (∫⁻ x, F x ∂μ.compProd (κ.map u)) =
      ∫⁻ x, F (x.1, u x.2) ∂μ.compProd κ := by
  have : IsSFiniteKernel (κ.map u) := inferInstance
  have hG : Measurable (fun z : X × Y => F (z.1, u z.2)) :=
    hF.comp (measurable_fst.prodMk (hu.comp measurable_snd))
  rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hG]
  exact lintegral_congr fun x =>
    Kernel.lintegral_map κ hu x (hF.comp (measurable_prodMk_left (x := x)))

instance referenceLaw_sFinite (d : ℕ) (σ : ℝ) : SFinite (referenceLaw d σ) := by
  unfold referenceLaw
  infer_instance

/-- The reference measure with the old actions. It is kept fixed when proving
dominated convergence for the pushforwards. -/
noncomputable def staticLaw {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) : Measure (Transcript d) :=
  (referenceLaw d σ).compProd p.joint

/-- Physical payoff after the two local postprocessings, with the likelihood
evaluated at the new sender action. -/
theorem postprocess_cost_lintegral {d : ℕ} (σ t : ℝ) (p : NonSignalingPolicy d)
    {f g : Signal d → Signal d} (hf : Measurable f) (hg : Measurable g) :
    policyCost σ t (p.postprocess f g hf hg) =
      ∫⁻ s, physicalPayoff t s.1 (f s.2.1, g s.2.2) ∂staticLaw σ p := by
  rw [policyCost_eq_reference_lintegral, p.postprocess_joint hf hg, staticLaw]
  have hF := measurable_physicalPayoff d t
  have hu : Measurable (fun uv : ActionPair d => (f uv.1, g uv.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  calc
    _ = ∫⁻ s, physicalPayoff t s.1 s.2 ∂(referenceLaw d σ).compProd
        (p.joint.map fun uv => (f uv.1, g uv.2)) :=
      (Measure.lintegral_compProd hF).symm
    _ = _ := lintegral_joint_map (referenceLaw d σ) p.joint hF hu

theorem staticLaw_physicalPayoff_integral {d : ℕ} (σ t : ℝ) (p : NonSignalingPolicy d) :
    (∫⁻ s, physicalPayoff t s.1 s.2 ∂staticLaw σ p) = policyCost σ t p := by
  rw [staticLaw, Measure.lintegral_compProd (measurable_physicalPayoff d t),
    policyCost_eq_reference_lintegral]

/-- Put a large action at the origin. This cutoff is Borel, does not increase
the action norm, and eventually leaves each fixed action unchanged. -/
noncomputable def clipAtZero {d : ℕ} (R : ℝ) (x : Signal d) : Signal d :=
  if ‖x‖ ≤ R then x else 0

theorem measurable_clipAtZero (d : ℕ) (R : ℝ) : Measurable (clipAtZero (d := d) R) := by
  exact measurable_id.piecewise (measurableSet_le measurable_norm measurable_const) measurable_const

theorem norm_clipAtZero_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Signal d) :
    ‖clipAtZero R x‖ ≤ R := by
  by_cases h : ‖x‖ ≤ R <;> simp [clipAtZero, h, hR]

theorem eventually_clipAtZero_eq {d : ℕ} (x : Signal d) :
    ∀ᶠ k : ℕ in atTop, clipAtZero (k : ℝ) x = x := by
  obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop k] with j hj
  have hj' : (k : ℝ) ≤ j := by exact_mod_cast hj
  simp [clipAtZero, hk.trans hj']

private theorem tendsto_clipAtZero_eval {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    (v : Signal d) (G : Signal d → Z) :
    Tendsto (fun k : ℕ => G (clipAtZero (k : ℝ) v)) atTop (𝓝 (G v)) :=
  tendsto_const_nhds.congr' ((eventually_clipAtZero_eq v).mono (fun _ h => congrArg G h.symm))

private theorem lintegral_tendsto_of_eventual_pointwise_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ≥0∞} {f bound : Ω → ℝ≥0∞}
    (hF : ∀ k, Measurable (F k)) (hbound : ∀ k s, F k s ≤ bound s)
    (hfin : (∫⁻ s, bound s ∂μ) ≠ ⊤)
    (heq : ∀ s, ∀ᶠ k in atTop, F k s = f s) :
    Tendsto (fun k => ∫⁻ s, F k s ∂μ) atTop (𝓝 (∫⁻ s, f s ∂μ)) :=
  tendsto_lintegral_of_dominated_convergence bound hF
    (fun k => ae_of_all _ (hbound k)) hfin
    (ae_of_all _ fun s => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (heq s)))

set_option maxHeartbeats 700000 in
private theorem measurable_postprocessed_payoff {d : ℕ} (t : ℝ)
    {f g : Signal d → Signal d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun s : Transcript d => physicalPayoff t s.1 (f s.2.1, g s.2.2)) := by
  have hu : Measurable (fun s : Transcript d => s.2.1) :=
    measurable_fst.comp measurable_snd
  have hv : Measurable (fun s : Transcript d => s.2.2) :=
    measurable_snd.comp measurable_snd
  have hg' : Measurable (fun s : Transcript d => (f s.2.1, g s.2.2)) :=
    (hf.comp hu).prodMk (hg.comp hv)
  let G : Transcript d → Transcript d := fun s => (s.1, (f s.2.1, g s.2.2))
  have hG : Measurable G := measurable_fst.prodMk hg'
  change Measurable ((fun s : Transcript d => physicalPayoff t s.1 s.2) ∘ G)
  exact (measurable_physicalPayoff d t).comp hG

private theorem receiver_truncated_payoff_le {d : ℕ} (t R : ℝ) (s : Transcript d) :
    physicalPayoff t s.1 (s.2.1, clipAtZero R s.2.2) ≤
      physicalPayoff t s.1 s.2 +
        noiseLikelihood (s.1.2 - s.2.1) * ENNReal.ofReal (‖s.2.1‖ ^ 2) := by
  by_cases h : ‖s.2.2‖ ≤ R
  · simp only [clipAtZero, ite_eq_left h]
    exact le_self_add
  · simp only [clipAtZero, ite_eq_right h, physicalPayoff, stageLoss, sub_zero, ← mul_add]
    gcongr
    exact le_self_add

set_option maxHeartbeats 600000 in
theorem receiver_truncated_cost_tendsto {d : ℕ} {σ t : ℝ} {p : NonSignalingPolicy d}
    (hp : FiniteActionMoments σ p) :
    Tendsto (fun k : ℕ => policyCost σ t
      (p.postprocess id (clipAtZero (k : ℝ)) measurable_id (measurable_clipAtZero d k)))
      atTop (𝓝 (policyCost σ t p)) := by
  let B : Transcript d → ℝ≥0∞ := fun s =>
    physicalPayoff t s.1 s.2 +
      noiseLikelihood (s.1.2 - s.2.1) * ENNReal.ofReal (‖s.2.1‖ ^ 2)
  have hnoise : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - s.2.1)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  have hBfin : (∫⁻ s, B s ∂staticLaw σ p) ≠ ⊤ := by
    dsimp only [B]
    rw [lintegral_add_left (measurable_physicalPayoff d t), staticLaw_physicalPayoff_integral]
    have hU : (∫⁻ s, noiseLikelihood (s.1.2 - s.2.1) * ENNReal.ofReal (‖s.2.1‖ ^ 2)
        ∂staticLaw σ p) < ⊤ := by
      change (∫⁻ s, noiseLikelihood (s.1.2 - s.2.1) * ENNReal.ofReal (‖s.2.1‖ ^ 2)
        ∂(((sourceLaw d σ).prod volume).compProd p.joint)) < ⊤
      have hm : Measurable (fun s : Transcript d => ENNReal.ofReal (‖s.2.1‖ ^ 2)) := by fun_prop
      calc
        _ = ∫⁻ s : Transcript d, ENNReal.ofReal (‖s.2.1‖ ^ 2) ∂actualLaw σ p :=
          (lintegral_withDensity_eq_lintegral_mul (staticLaw σ p) hnoise hm).symm
        _ < ⊤ := (lintegral_mono (fun s : Transcript d => ENNReal.ofReal_le_ofReal
          (by linarith [sq_nonneg ‖s.2.2‖] :
            ‖s.2.1‖ ^ 2 ≤ ‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2))).trans_lt hp
    exact (ENNReal.add_lt_top.2 ⟨policyCost_finite_of_moments hp, hU⟩).ne
  let F (k : ℕ) (s : Transcript d) := physicalPayoff t s.1 (s.2.1, clipAtZero (k : ℝ) s.2.2)
  have hfun (k : ℕ) : policyCost σ t
      (p.postprocess id (clipAtZero (k : ℝ)) measurable_id (measurable_clipAtZero d k)) =
        ∫⁻ s, F k s ∂staticLaw σ p :=
    postprocess_cost_lintegral (d := d) σ t p (f := id) (g := clipAtZero (k : ℝ))
      measurable_id (measurable_clipAtZero d k)
  have hbase := staticLaw_physicalPayoff_integral σ t p
  have hl : Tendsto (fun k => ∫⁻ s, F k s ∂staticLaw σ p)
      atTop (𝓝 (∫⁻ s, physicalPayoff t s.1 s.2 ∂staticLaw σ p)) := by
    refine lintegral_tendsto_of_eventual_pointwise_eq (F := F) (bound := B)
      (fun k => ?_) (fun k s => receiver_truncated_payoff_le t k s) hBfin (fun s => ?_)
    · exact measurable_postprocessed_payoff t (f := id) (g := clipAtZero (k : ℝ))
        measurable_id (measurable_clipAtZero d k)
    · exact (eventually_clipAtZero_eq s.2.2).mono (fun _ h => congrArg
        (fun v => physicalPayoff t s.1 (s.2.1, v)) h)
  rw [hbase] at hl
  exact hl.congr (fun k => (hfun k).symm)

private noncomputable def zeroSenderEnvelope {d : ℕ} (t C : ℝ) (xy : InputPair d) : ℝ≥0∞ :=
  noiseLikelihood xy.2 * (ENNReal.ofReal t * ENNReal.ofReal (‖xy.1‖ ^ 2) + ENNReal.ofReal (C ^ 2))

private theorem zeroSenderEnvelope_integral_lt_top (d : ℕ) (σ t C : ℝ) :
    (∫⁻ xy, zeroSenderEnvelope (d := d) t C xy ∂referenceLaw d σ) < ⊤ := by
  let g (x : Signal d) :=
    ENNReal.ofReal t * ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal (C ^ 2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hn := noiseLikelihood_measurable d
  unfold zeroSenderEnvelope referenceLaw
  simp_rw [mul_comm (noiseLikelihood _)]
  rw [lintegral_prod_mul hg.aemeasurable hn.aemeasurable, noiseLikelihood_integrates_to_one, mul_one]
  change (∫⁻ x, g x ∂sourceLaw d σ) < ⊤
  dsimp [g]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (source_secondMoment_finite d σ), ENNReal.ofReal_lt_top⟩

set_option maxHeartbeats 600000 in
theorem sender_truncated_cost_tendsto {d : ℕ} {σ t C : ℝ} (p : NonSignalingPolicy d)
    {g : Signal d → Signal d} (hg : Measurable g) (hC : 0 ≤ C) (hgb : ∀ v, ‖g v‖ ≤ C)
    (hfin : policyCost σ t (p.postprocess id g measurable_id hg) < ⊤) :
    Tendsto (fun k : ℕ => policyCost σ t
      (p.postprocess (clipAtZero (k : ℝ)) g (measurable_clipAtZero d k) hg))
      atTop (𝓝 (policyCost σ t (p.postprocess id g measurable_id hg))) := by
  let F : Transcript d → ℝ≥0∞ := fun s => physicalPayoff t s.1 (s.2.1, g s.2.2)
  let B : Transcript d → ℝ≥0∞ := fun s => F s + zeroSenderEnvelope t C s.1
  have hFm : Measurable F := measurable_postprocessed_payoff t (f := id) (g := g) measurable_id hg
  have hZ : Measurable (zeroSenderEnvelope (d := d) t C) := by
    unfold zeroSenderEnvelope
    exact ((noiseLikelihood_measurable d).comp measurable_snd).mul (by fun_prop)
  have hB : (∫⁻ s, B s ∂staticLaw σ p) ≠ ⊤ := by
    have hZF : (∫⁻ s, zeroSenderEnvelope t C s.1 ∂staticLaw σ p) < ⊤ := by
      have hm : (staticLaw σ p).map Prod.fst = referenceLaw d σ :=
        Measure.fst_compProd (referenceLaw d σ) p.joint
      calc
        _ = ∫⁻ xy, zeroSenderEnvelope t C xy ∂(staticLaw σ p).map Prod.fst :=
          (lintegral_map hZ measurable_fst).symm
        _ = ∫⁻ xy, zeroSenderEnvelope t C xy ∂referenceLaw d σ :=
          congrArg (fun μ => ∫⁻ xy, zeroSenderEnvelope t C xy ∂μ) hm
        _ < ⊤ := zeroSenderEnvelope_integral_lt_top d σ t C
    have hFfin : (∫⁻ s, F s ∂staticLaw σ p) < ⊤ := by
      have hval : policyCost σ t (p.postprocess id g measurable_id hg) =
          ∫⁻ s, F s ∂staticLaw σ p :=
        postprocess_cost_lintegral (d := d) σ t p (f := id) (g := g) measurable_id hg
      exact hval ▸ hfin
    change (∫⁻ s, F s + zeroSenderEnvelope t C s.1 ∂staticLaw σ p) ≠ ⊤
    rw [lintegral_add_left hFm]
    exact (ENNReal.add_lt_top.2 ⟨hFfin, hZF⟩).ne
  let P (k : ℕ) (s : Transcript d) :=
    physicalPayoff t s.1 (clipAtZero (k : ℝ) s.2.1, g s.2.2)
  have hfun (k : ℕ) : policyCost σ t
      (p.postprocess (clipAtZero (k : ℝ)) g (measurable_clipAtZero d k) hg) =
        ∫⁻ s, P k s ∂staticLaw σ p :=
    postprocess_cost_lintegral (d := d) σ t p (f := clipAtZero (k : ℝ)) (g := g)
      (measurable_clipAtZero d k) hg
  have hbase : policyCost σ t (p.postprocess id g measurable_id hg) =
      ∫⁻ s, F s ∂staticLaw σ p :=
    postprocess_cost_lintegral (d := d) σ t p (f := id) (g := g) measurable_id hg
  have hl : Tendsto (fun k => ∫⁻ s, P k s ∂staticLaw σ p)
      atTop (𝓝 (∫⁻ s, F s ∂staticLaw σ p)) := by
    refine lintegral_tendsto_of_eventual_pointwise_eq (F := P) (bound := B)
      (fun k => ?_) (fun k s => ?_) hB (fun s => ?_)
    · exact measurable_postprocessed_payoff t (f := clipAtZero (k : ℝ)) (g := g)
        (measurable_clipAtZero d k) hg
    · by_cases h : ‖s.2.1‖ ≤ (k : ℝ)
      · simp only [P, clipAtZero, ite_eq_left h, B, F]
        exact le_self_add
      · have hz : physicalPayoff t s.1 (0, g s.2.2) ≤ zeroSenderEnvelope t C s.1 := by
          unfold physicalPayoff stageLoss zeroSenderEnvelope
          rw [sub_zero, zero_sub, zero_sub, norm_neg, norm_neg]
          gcongr
          exact hgb _
        have hb : zeroSenderEnvelope t C s.1 ≤ B s := by
          change _ ≤ F s + _
          simpa only [zero_add] using
            add_le_add (show (0 : ℝ≥0∞) ≤ F s from bot_le)
              (le_refl (zeroSenderEnvelope t C s.1))
        simpa only [P, clipAtZero, ite_eq_right h] using hz.trans hb
    · exact (eventually_clipAtZero_eq s.2.1).mono (fun _ h => congrArg
        (fun u => physicalPayoff t s.1 (u, g s.2.2)) h)
  rw [← hbase] at hl
  exact hl.congr (fun k => (hfun k).symm)

/-- Sequential local truncation provides a bounded-action strategy at any
strictly larger cost threshold. The sender and receiver cutoffs may differ. -/
theorem exists_bounded_postprocess_cost_lt {d : ℕ} {σ t : ℝ} {p : NonSignalingPolicy d}
    (hp : FiniteActionMoments σ p) {a : ℝ≥0∞} (ha : policyCost σ t p < a) :
    ∃ k m : ℕ,
      let q := p.postprocess (clipAtZero (k : ℝ)) (clipAtZero (m : ℝ))
        (measurable_clipAtZero d k) (measurable_clipAtZero d m)
      policyCost σ t q < a := by
  obtain ⟨m, hm⟩ := ((receiver_truncated_cost_tendsto hp).eventually_lt_const ha).exists
  have hmfin := hm.trans_le le_top
  obtain ⟨k, hk⟩ := ((sender_truncated_cost_tendsto p (measurable_clipAtZero d m)
    (Nat.cast_nonneg m) (norm_clipAtZero_le (Nat.cast_nonneg m)) hmfin).eventually_lt_const hm).exists
  exact ⟨k, m, hk⟩

#print axioms NonSignalingPolicy.postprocess
#print axioms receiver_truncated_cost_tendsto
#print axioms sender_truncated_cost_tendsto
#print axioms exists_bounded_postprocess_cost_lt

end Journal.Gaussian
