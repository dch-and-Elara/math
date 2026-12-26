import Gaussian.QuantumValueFinite

namespace Journal.Gaussian
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- An arbitrary draw independent of the source and channel. Its coordinates
may include shared randomness and both controllers' private random tapes. -/
structure RandomizedPolicy (d : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  seeds : @Measure Ω space
  probability : @IsProbabilityMeasure Ω space seeds
  send : Signal d × Ω → Signal d
  receive : Signal d × Ω → Signal d
  sendMeas : Measurable send
  receiveMeas : Measurable receive

attribute [instance] RandomizedPolicy.space RandomizedPolicy.probability

namespace RandomizedPolicy

variable {d : ℕ} (p : RandomizedPolicy d)

def fixed (r : p.Ω) : DeterministicPolicy d where
  sender x := p.send (x,r)
  receiver y := p.receive (y,r)
  sender_measurable := p.sendMeas.comp (measurable_id.prodMk measurable_const)
  receiver_measurable := p.receiveMeas.comp (measurable_id.prodMk measurable_const)

def act (xy : Signal d × Signal d) (r : p.Ω) : Signal d × Signal d :=
  (p.send (xy.1,r),p.receive (xy.2,r))

theorem actMeas : Measurable (Function.uncurry p.act) :=
  (p.sendMeas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (p.receiveMeas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem actMeasAt (z : Signal d × Signal d) : Measurable (p.act z) :=
  p.actMeas.comp (measurable_const.prodMk measurable_id)

noncomputable def staticKernel :
    Kernel (Signal d × Signal d) (Signal d × Signal d) where
  toFun z := p.seeds.map (p.act z)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply (p.actMeasAt _) hs]
    exact measurable_measure_prodMk_left (ν := p.seeds) (p.actMeas hs)

noncomputable def toNonSignaling : NonSignalingPolicy d where
  joint := p.staticKernel
  probability := ⟨fun z =>
    (Measure.isProbabilityMeasure_map_iff (p.actMeasAt z).aemeasurable).mpr inferInstance⟩
  sender_local := by
    intro x y z
    change (p.seeds.map (p.act (x,y))).map _ = (p.seeds.map (p.act (x,z))).map _
    rw [Measure.map_map measurable_fst (p.actMeasAt _),
      Measure.map_map measurable_fst (p.actMeasAt _)]
    rfl
  receiver_local := by
    intro x y z
    change (p.seeds.map (p.act (x,z))).map _ = (p.seeds.map (p.act (y,z))).map _
    rw [Measure.map_map measurable_snd (p.actMeasAt _),
      Measure.map_map measurable_snd (p.actMeasAt _)]
    rfl

private noncomputable def integrand (f : Transcript d → ℝ≥0∞) (xy : Signal d × Signal d) (r : p.Ω) :=
  noiseLikelihood (xy.2 - (p.act xy r).1) * f (xy,p.act xy r)

private theorem integrand_meas {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (p.integrand f)) :=
  ((noiseLikelihood_measurable d).comp
    ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp p.actMeas))).mul
      (hf.comp (measurable_fst.prodMk p.actMeas))

private theorem at_seed {σ : ℝ} {f : Transcript d → ℝ≥0∞}
    (hf : Measurable f) (r : p.Ω) :
    (∫⁻ xy, p.integrand f xy r ∂(sourceLaw d σ).prod volume) =
      ∫⁻ s, f s ∂actualLaw σ (p.fixed r).toNonSignaling := by
  have hg : Measurable (fun xy : Signal d × Signal d => (xy, r)) := by fun_prop
  have hm := (p.integrand_meas hf).comp hg
  change Measurable (fun xy => p.integrand f xy r) at hm
  rw [lintegral_prod _ hm.aemeasurable, DeterministicPolicy.actualLaw_lintegral _ _ hf]
  rfl

/-- Mixing commutes with the physical channel weighting, including
unbounded nonnegative tests. No conditional independence given Y is used. -/
theorem physical_mixture (σ : ℝ) {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂actualLaw σ p.toNonSignaling) =
      ∫⁻ r, ∫⁻ s, f s ∂actualLaw σ (p.fixed r).toNonSignaling ∂p.seeds := by
  let l : Transcript d → ℝ≥0∞ := fun s => noiseLikelihood (s.1.2 - s.2.1)
  have hl : Measurable l := (noiseLikelihood_measurable d).comp (by fun_prop)
  unfold actualLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hl hf,
    Measure.lintegral_compProd (hl.mul hf)]
  trans ∫⁻ xy, ∫⁻ r, p.integrand f xy r ∂p.seeds ∂(sourceLaw d σ).prod volume
  · apply lintegral_congr
    intro z
    have hm : Measurable (fun uv => l (z,uv) * f (z,uv)) :=
      (hl.mul hf).comp (measurable_const.prodMk measurable_id)
    exact lintegral_map hm (p.actMeasAt z)
  · rw [lintegral_lintegral_swap (p.integrand_meas hf).aemeasurable]
    exact lintegral_congr (p.at_seed hf)

theorem seed_measurable (σ : ℝ) {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun r => ∫⁻ s, f s ∂actualLaw σ (p.fixed r).toNonSignaling) := by
  simp_rw [← p.at_seed hf]
  exact (p.integrand_meas hf).lintegral_prod_left'


theorem finite_moments_ae {σ : ℝ} (hm : FiniteActionMoments σ p.toNonSignaling) :
    ∀ᵐ r ∂p.seeds, FiniteActionMoments σ (p.fixed r).toNonSignaling := by
  let f : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ s, f s ∂actualLaw σ p.toNonSignaling) < ⊤ at hm
  rw [p.physical_mixture σ hf] at hm
  exact ae_lt_top (p.seed_measurable σ hf) hm.ne

theorem cost_mixture (σ t : ℝ) :
    policyCost σ t p.toNonSignaling =
      ∫⁻ r, policyCost σ t (p.fixed r).toNonSignaling ∂p.seeds := by
  unfold policyCost
  exact p.physical_mixture σ (by fun_prop)

theorem deterministicValue_le_cost {σ : ℝ} (t : ℝ)
    (hm : FiniteActionMoments σ p.toNonSignaling) :
    deterministicValue d σ t ≤ policyCost σ t p.toNonSignaling := by
  rw [p.cost_mixture]
  calc
    _ = ∫⁻ _r, deterministicValue d σ t ∂p.seeds := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [p.finite_moments_ae hm] with r hr
      exact iInf_le (fun q : {q : DeterministicPolicy d //
        FiniteActionMoments σ q.toNonSignaling} =>
          policyCost σ t q.1.toNonSignaling) ⟨p.fixed r, hr⟩

end RandomizedPolicy

noncomputable def DeterministicPolicy.randomize {d : ℕ} (p : DeterministicPolicy d) :
    RandomizedPolicy d where
  Ω := Unit
  space := inferInstance
  seeds := Measure.dirac ()
  probability := by infer_instance
  send z := p.sender z.1
  receive z := p.receiver z.1
  sendMeas := p.sender_measurable.comp measurable_fst
  receiveMeas := p.receiver_measurable.comp measurable_fst

@[simp] theorem DeterministicPolicy.randomize_static {d : ℕ} (p : DeterministicPolicy d) :
    p.randomize.toNonSignaling = p.toNonSignaling := by
  suffices h : p.randomize.toNonSignaling.joint = p.toNonSignaling.joint by
    exact (by
      have ext : ∀ a b : NonSignalingPolicy d, a.joint = b.joint → a = b := by
        rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ hab
        cases hab
        rfl
      exact ext _ _ h)
  ext z s hs
  let v := (p.sender z.1, p.receiver z.2)
  change (Measure.dirac ()).map (fun _ : Unit => v) s = Measure.dirac v s
  rw [Measure.map_dirac' measurable_const]

noncomputable def randomizedValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : RandomizedPolicy d // FiniteActionMoments σ p.toNonSignaling},
    policyCost σ t p.1.toNonSignaling

/-- Arbitrary common randomness, including both private tapes, does not
improve the infimum in the original Gaussian channel. -/
theorem randomizedValue_eq (d : ℕ) (σ t : ℝ) :
    randomizedValue d σ t = deterministicValue d σ t := by
  refine le_antisymm (le_iInf fun q => ?_) (le_iInf fun p =>
    p.1.deterministicValue_le_cost t p.2)
  have hm : FiniteActionMoments σ q.1.randomize.toNonSignaling := by
    rw [DeterministicPolicy.randomize_static]
    exact q.2
  have h : randomizedValue d σ t ≤ policyCost σ t q.1.randomize.toNonSignaling :=
    iInf_le (fun p : {p : RandomizedPolicy d // FiniteActionMoments σ p.toNonSignaling} =>
      policyCost σ t p.1.toNonSignaling) ⟨_,hm⟩
  simpa only [DeterministicPolicy.randomize_static] using h

#print axioms RandomizedPolicy.physical_mixture
#print axioms randomizedValue_eq
end Journal.Gaussian

