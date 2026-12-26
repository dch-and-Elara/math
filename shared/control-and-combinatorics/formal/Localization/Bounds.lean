import Localization.Static
import Comparison.Cost
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace Journal.Localization

open Journal.Gaussian Journal.Comparison MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {d : ℕ}

noncomputable def weightedStatic (σ : ℝ) (p : NonSignalingPolicy d) (A : Set (SenderMark d))
    (W B : Set (Signal d)) (ρ : Signal d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in W, ρ y * staticAt σ p y (sliceEvent A B)

private theorem weightedStatic_le (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {W B : Set (Signal d)}
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hB : MeasurableSet B)
    {ρ : Signal d → ℝ≥0∞} {C : ℝ≥0∞} (hρC : ∀ y ∈ W, ρ y ≤ C) :
    weightedStatic σ p A W B ρ ≤ C * staticLaw σ p (staticEvent A W B) := by
  rw [weightedStatic, staticLaw_staticEvent σ p hA hW hB,
    ← lintegral_const_mul _ (measurable_staticAt_apply σ p (measurableSet_sliceEvent hA hB))]
  exact setLIntegral_mono (measurable_const.mul (measurable_staticAt_apply σ p (measurableSet_sliceEvent hA hB)))
    (fun y hy => mul_le_mul_left (hρC y hy) _)

private theorem receiverMass_le_exception_add (σ : ℝ) (p : NonSignalingPolicy d)
    {G : Set (SenderMark d)} {W B : Set (Signal d)} (hG : MeasurableSet G) (hB : MeasurableSet B)
    {ρ : Signal d → ℝ≥0∞} (hρ : Measurable ρ) :
    receiverMass p W B ρ ≤
      senderLaw σ p Gᶜ * observationMass W ρ + weightedStatic σ p G W B ρ := by
  have hpoint (y : Signal d) : receiverKernel p y B ≤
      senderLaw σ p Gᶜ + staticAt σ p y (sliceEvent G B) := by
    rw [← staticAt_receiver σ p y hB, ← staticAt_sender σ p y hG.compl]
    have hsub : sliceEvent univ B ⊆ sliceEvent Gᶜ univ ∪ sliceEvent G B := by
      intro s hs
      by_cases h : (s.1, s.2.1) ∈ G
      · exact Or.inr ⟨h, hs.2⟩
      · exact Or.inl ⟨h, mem_univ _⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  calc
    _ ≤ ∫⁻ y in W, senderLaw σ p Gᶜ * ρ y + ρ y * staticAt σ p y (sliceEvent G B) := by
      refine lintegral_mono fun y => ?_
      simpa only [mul_add, mul_comm (ρ y) (senderLaw σ p Gᶜ)] using mul_le_mul_right (hpoint y) (ρ y)
    _ = _ := by
      have hm : Measurable (fun y => senderLaw σ p Gᶜ * ρ y) := measurable_const.mul hρ
      rw [lintegral_add_left hm, lintegral_const_mul _ hρ]
      rfl

private theorem senderMass_le_drop_add (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {I W B : Set (Signal d)}
    (hA : MeasurableSet A) (hI : MeasurableSet I) (hB : MeasurableSet B) (hAI : A ⊆ Prod.fst ⁻¹' I)
    {ρ : Signal d → ℝ≥0∞} (hρ : Measurable ρ) :
    senderLaw σ p A * observationMass W ρ ≤
      sourceLaw d σ I * receiverMass p W B ρ + weightedStatic σ p A W Bᶜ ρ := by
  have hpoint (y : Signal d) : senderLaw σ p A ≤
      sourceLaw d σ I * receiverKernel p y B + staticAt σ p y (sliceEvent A Bᶜ) := by
    rw [← staticAt_sender σ p y hA, ← staticAt_source_receiver σ p y hI hB]
    have hsub : sliceEvent A univ ⊆ sliceEvent (Prod.fst ⁻¹' I) B ∪ sliceEvent A Bᶜ := by
      intro s hs
      by_cases h : s.2.2 ∈ B
      · exact Or.inl ⟨hAI hs.1, h⟩
      · exact Or.inr ⟨hs.1, h⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hmeas : Measurable (fun y => ρ y * receiverKernel p y B) := hρ.mul ((receiverKernel p).measurable_coe hB)
  calc
    _ = ∫⁻ y in W, senderLaw σ p A * ρ y := (lintegral_const_mul _ hρ).symm
    _ ≤ ∫⁻ y in W, sourceLaw d σ I * (ρ y * receiverKernel p y B) +
        ρ y * staticAt σ p y (sliceEvent A Bᶜ) := by
      refine lintegral_mono fun y => ?_
      simpa only [mul_add, mul_comm (ρ y) (senderLaw σ p A), mul_left_comm (ρ y) (sourceLaw d σ I)] using
        mul_le_mul_right (hpoint y) (ρ y)
    _ = _ := by
      have hm : Measurable (fun y => sourceLaw d σ I * (ρ y * receiverKernel p y B)) := measurable_const.mul hmeas
      rw [lintegral_add_left hm, lintegral_const_mul _ hmeas]
      rfl

/-- The Gaussian likelihood floor on a physical Euclidean ball. -/
noncomputable def gaussianFloor (d : ℕ) (radius : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(radius ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d)

theorem gaussianFloor_ne_zero (d : ℕ) (r : ℝ) : gaussianFloor d r ≠ 0 := by
  unfold gaussianFloor
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem gaussianFloor_le_likelihood {r : ℝ} {n : Signal d} (hn : ‖n‖ ≤ r) :
    gaussianFloor d r ≤ noiseLikelihood n := by
  unfold gaussianFloor noiseLikelihood
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (norm_nonneg n) hn 2
  linarith only [hs]

private theorem staticLaw_le_cost_div (σ : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) {F : Transcript d → ℝ≥0∞} (hF : Measurable F)
    {E H : Set (Transcript d)} (hE : MeasurableSet E) (hEH : E ⊆ H) {r k : ℝ} (hk : 0 < k)
    (hnoise : ∀ s ∈ E, ‖noise c s‖ ≤ r) (hcost : ∀ s ∈ E, ENNReal.ofReal k ≤ F s) :
    staticLaw σ p E ≤ (∫⁻ s in H, F s ∂law σ p c) / (gaussianFloor d r * ENNReal.ofReal k) := by
  have hL : Measurable (fun s => noiseLikelihood (noise c s)) :=
    (noiseLikelihood_measurable d).comp (measurable_noise hc)
  have hK : gaussianFloor d r * ENNReal.ofReal k ≠ 0 :=
    mul_ne_zero (gaussianFloor_ne_zero d r) (ENNReal.ofReal_pos.mpr hk).ne'
  have hKt : gaussianFloor d r * ENNReal.ofReal k ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.le_div_iff_mul_le (Or.inl hK) (Or.inl hKt)).mpr
  rw [mul_comm, ← setLIntegral_const]
  calc
    _ ≤ ∫⁻ s in E, noiseLikelihood (noise c s) * F s ∂staticLaw σ p :=
      setLIntegral_mono (hL.mul hF) fun s hs => mul_le_mul' (gaussianFloor_le_likelihood (hnoise s hs)) (hcost s hs)
    _ = ∫⁻ s in E, F s ∂law σ p c := by
      rw [law, restrict_withDensity hE, lintegral_withDensity_eq_lintegral_mul _ hL hF]
      rfl
    _ ≤ _ := lintegral_mono_set hEH

def senderDisplacement (a : ℝ) (m : SenderMark d) : Signal d := m.2 - affineAction a m

@[fun_prop] theorem measurable_senderDisplacement (a : ℝ) : Measurable (senderDisplacement (d := d) a) :=
  measurable_snd.sub (measurable_affineAction a)

def discarded (a h : ℝ) : Set (SenderMark d) := {m | h < ‖senderDisplacement a m‖}

def smallSender (a h z : ℝ) : Set (SenderMark d) :=
  {m | ‖senderDisplacement a m‖ ≤ h ∧ ‖senderDisplacement a m‖ ≤ z ∧ ‖affineAction a m‖ ≤ z}

theorem measurableSet_smallSender (a h z : ℝ) : MeasurableSet (smallSender (d := d) a h z) :=
  (measurableSet_le (measurable_senderDisplacement a).norm (measurable_const (a := h))).inter
    ((measurableSet_le (measurable_senderDisplacement a).norm (measurable_const (a := z))).inter
      (measurableSet_le (measurable_affineAction a).norm (measurable_const (a := z))))

noncomputable def senderEnergy (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ m, ENNReal.ofReal (‖clippedShift a h m‖ ^ 2) ∂senderLaw σ p

noncomputable def sourceTail (d : ℕ) (σ a z : ℝ) : ℝ≥0∞ :=
  sourceLaw d σ {x | z < ‖a • x‖}

noncomputable def retainedTracking (σ a b h : ℝ) (p : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ s in retained a h, ENNReal.ofReal (‖centeredOffset b (clippedShift a h) s‖ ^ 2)
      ∂law σ p (shiftedAction a (clippedShift a h))

noncomputable def discardedTracking (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ s in (retained a h)ᶜ, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ∂actualLaw σ p

theorem senderEnergy_eq_integral (σ a h : ℝ) (p : NonSignalingPolicy d) (hh : 0 ≤ h) :
    senderEnergy σ a h p = ENNReal.ofReal (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) := by
  exact (ofReal_integral_eq_lintegral_ofReal
    ((law_memLp_clippedShift σ a h p hh).integrable_norm_pow (by decide)) (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem retainedTracking_eq_integral (σ a b h : ℝ) (p : NonSignalingPolicy d) (hh : 0 ≤ h)
    (hr : MemLp (receiverOffset b) 2 (law σ p (shiftedAction a (clippedShift a h)))) :
    retainedTracking σ a b h p = ENNReal.ofReal (∫ s in retained a h,
      ‖centeredOffset b (clippedShift a h) s‖ ^ 2 ∂law σ p (shiftedAction a (clippedShift a h))) := by
  have hs := law_memLp_centeredOffset σ b p (measurable_shiftedAction a (measurable_clippedShift a h))
    (law_memLp_clippedShift σ a h p hh) hr
  exact (ofReal_integral_eq_lintegral_ofReal (hs.integrable_norm_pow (by decide)).restrict
    (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem discardedTracking_le_policyCost (σ a h t : ℝ) (p : NonSignalingPolicy d) :
    discardedTracking σ a h p ≤ policyCost σ t p := by
  unfold discardedTracking policyCost
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ∂actualLaw σ p :=
      lintegral_mono' (Measure.restrict_le_self (μ := actualLaw σ p) (s := (retained a h)ᶜ)) le_rfl
    _ ≤ _ := lintegral_mono fun _ => le_add_of_nonneg_left zero_le

/-- The exceptional sender mass in `@local`, with the retained energy as the Markov bound. -/
theorem smallSender_compl_le (σ a h z : ℝ) (p : NonSignalingPolicy d) (hz : 0 < z) :
    senderLaw σ p (smallSender a h z)ᶜ ≤
      senderLaw σ p (discarded a h) + senderEnergy σ a h p / ENNReal.ofReal (z ^ 2) + sourceTail d σ a z := by
  let V : Set (SenderMark d) := {m | ENNReal.ofReal (z ^ 2) ≤ ENNReal.ofReal (‖clippedShift a h m‖ ^ 2)}
  let T : Set (Signal d) := {x | z < ‖a • x‖}
  have hsub : (smallSender a h z)ᶜ ⊆ (discarded a h ∪ V) ∪ Prod.fst ⁻¹' T := by
    intro m hm
    by_cases hr : ‖senderDisplacement a m‖ ≤ h
    · by_cases hδ : ‖senderDisplacement a m‖ ≤ z
      · exact Or.inr (lt_of_not_ge (fun hu => hm ⟨hr, hδ, hu⟩))
      · have hev : clippedShift a h m = senderDisplacement a m := ite_eq_left hr
        apply Or.inl ∘ Or.inr
        change ENNReal.ofReal (z ^ 2) ≤ ENNReal.ofReal (‖clippedShift a h m‖ ^ 2)
        rw [hev]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hz.le (le_of_not_ge hδ) 2)
    · exact Or.inl (Or.inl (lt_of_not_ge hr))
  have hV : senderLaw σ p V ≤ senderEnergy σ a h p / ENNReal.ofReal (z ^ 2) :=
    meas_ge_le_lintegral_div (by fun_prop) (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hz)).ne' ENNReal.ofReal_ne_top
  have hT : senderLaw σ p (Prod.fst ⁻¹' T) = sourceTail d σ a z := by
    rw [← Measure.map_apply measurable_fst (show MeasurableSet T from measurableSet_lt measurable_const (by fun_prop)),
      senderLaw_map_source]
    rfl
  calc
    _ ≤ senderLaw σ p ((discarded a h ∪ V) ∪ Prod.fst ⁻¹' T) := measure_mono hsub
    _ ≤ senderLaw σ p (discarded a h) + senderLaw σ p V + senderLaw σ p (Prod.fst ⁻¹' T) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by rw [hT]; exact add_le_add (add_le_add le_rfl hV) le_rfl

/-- Fixed-parameter form of `@local`. The observation weight is bounded by `C` relative to volume. -/
theorem local_bound (σ a b h z r : ℝ) (p : NonSignalingPolicy d) (hz : 0 < z)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbz : b * r ≤ z)
    {W : Set (Signal d)} (hW : MeasurableSet W) (hr : ∀ y ∈ W, ‖y‖ ≤ r)
    {ρ : Signal d → ℝ≥0∞} {C : ℝ≥0∞} (hρ : Measurable ρ) (hρC : ∀ y ∈ W, ρ y ≤ C) :
    receiverMass p W (receiverTail (3 * z)) ρ ≤
      (senderLaw σ p (discarded a h) + senderEnergy σ a h p / ENNReal.ofReal (z ^ 2) + sourceTail d σ a z) *
        observationMass W ρ + C * (retainedTracking σ a b h p / (gaussianFloor d (r + 2 * z) * ENNReal.ofReal (z ^ 2))) := by
  let G : Set (SenderMark d) := smallSender a h z
  let B : Set (Signal d) := receiverTail (3 * z)
  let δ := clippedShift (d := d) a h
  let c := shiftedAction a δ
  let F (s : Transcript d) := ENNReal.ofReal (‖centeredOffset b δ s‖ ^ 2)
  have hG : MeasurableSet G := measurableSet_smallSender a h z
  have hB : MeasurableSet B := measurableSet_receiverTail _
  have hμ : staticLaw σ p (staticEvent G W B) ≤
      retainedTracking σ a b h p / (gaussianFloor d (r + 2 * z) * ENNReal.ofReal (z ^ 2)) := by
    refine staticLaw_le_cost_div σ p (c := c) (F := F) (measurable_shiftedAction a (measurable_clippedShift a h))
      (by unfold F; fun_prop) (measurableSet_staticEvent hG hW hB) (fun _ hs => hs.2.1.1) (sq_pos_of_pos hz) ?_ ?_
    · intro s hs
      have hδ : δ (senderMark s) = senderDisplacement a (senderMark s) := ite_eq_left hs.2.1.1
      have hcm : ‖c (senderMark s)‖ ≤ 2 * z := by
        change ‖affineAction a (senderMark s) + δ (senderMark s)‖ ≤ 2 * z
        rw [hδ]
        exact (norm_add_le _ _).trans (by linarith only [hs.2.1.2.1, hs.2.1.2.2])
      exact (norm_sub_le _ _).trans (add_le_add (hr _ hs.1) hcm)
    · intro s hs
      have hδ : δ (senderMark s) = senderDisplacement a (senderMark s) := ite_eq_left hs.2.1.1
      have hy : ‖b • s.1.2‖ ≤ z := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        exact (mul_le_mul_of_nonneg_left (hr _ hs.1) hb).trans hbz
      have hv : ‖(1 - b) • δ (senderMark s)‖ ≤ z := by
        rw [hδ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb')]
        have hm := mul_le_mul_of_nonneg_left hs.2.1.2.1 (sub_nonneg.mpr hb')
        exact hm.trans (by nlinarith only [mul_nonneg hb hz.le])
      have hnorm : z ≤ ‖centeredOffset b δ s‖ := by
        have he : s.2.2 = centeredOffset b δ s + (1 - b) • δ (senderMark s) + b • s.1.2 := by
          simp only [centeredOffset, receiverOffset, sub_add_cancel]
        have ht : ‖s.2.2‖ ≤ ‖centeredOffset b δ s‖ + ‖(1 - b) • δ (senderMark s)‖ + ‖b • s.1.2‖ := by
          conv_lhs => rw [he]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have hl : 3 * z < ‖s.2.2‖ := hs.2.2
        linarith only [hl, ht, hy, hv]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hz.le hnorm 2)
  exact (receiverMass_le_exception_add σ p hG hB hρ).trans <| add_le_add
    (mul_le_mul_left (smallSender_compl_le σ a h z p hz) _)
    ((weightedStatic_le σ p hG hW hB hρC).trans (mul_le_mul_right hμ C))

/-- On a sender box `A` contained in the discarded event, drop the sender restriction
    only for the large receiver tail. The complementary outcomes force physical tracking cost. -/
theorem drop_tracking_bound (σ a h v g r : ℝ) (p : NonSignalingPolicy d) (hg : 0 < g)
    {A : Set (SenderMark d)} {I W : Set (Signal d)}
    (hA : MeasurableSet A) (hI : MeasurableSet I) (hW : MeasurableSet W)
    (hAI : A ⊆ Prod.fst ⁻¹' I) (hD : A ⊆ discarded a h)
    (hgap : ∀ m ∈ A, v + g ≤ ‖m.2‖) (hnoise : ∀ m ∈ A, ∀ y ∈ W, ‖y - m.2‖ ≤ r)
    {ρ : Signal d → ℝ≥0∞} {C : ℝ≥0∞} (hρ : Measurable ρ) (hρC : ∀ y ∈ W, ρ y ≤ C) :
    senderLaw σ p A * observationMass W ρ ≤
      sourceLaw d σ I * receiverMass p W (receiverTail v) ρ +
        C * (discardedTracking σ a h p / (gaussianFloor d r * ENNReal.ofReal (g ^ 2))) := by
  have hB : MeasurableSet (receiverTail (d := d) v) := measurableSet_receiverTail v
  have hμ : staticLaw σ p (staticEvent A W (receiverTail v)ᶜ) ≤
      discardedTracking σ a h p / (gaussianFloor d r * ENNReal.ofReal (g ^ 2)) := by
    rw [discardedTracking, ← law_actual σ p]
    refine staticLaw_le_cost_div σ p (c := Prod.snd) measurable_snd (by fun_prop)
      (measurableSet_staticEvent hA hW hB.compl) ?_ (sq_pos_of_pos hg) ?_ ?_
    · intro s hs hret
      have hbad : h < ‖senderDisplacement a (senderMark s)‖ := hD hs.2.1
      exact (not_lt_of_ge hret) hbad
    · exact fun s hs => hnoise (senderMark s) hs.2.1 s.1.2 hs.1
    · intro s hs
      have hlarge := hgap (senderMark s) hs.2.1
      have hsmall : ‖s.2.2‖ ≤ v := le_of_not_gt hs.2.2
      have hdiff := norm_sub_norm_le (s.2.1) (s.2.2)
      have hnorm : g ≤ ‖s.2.1 - s.2.2‖ := by
        change v + g ≤ ‖s.2.1‖ at hlarge
        linarith only [hlarge, hsmall, hdiff]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hg.le hnorm 2)
  exact (senderMass_le_drop_add σ p hA hI hB hAI hρ).trans <| add_le_add le_rfl
    ((weightedStatic_le σ p hA hW hB.compl hρC).trans (mul_le_mul_right hμ C))

end Journal.Localization

#print axioms Journal.Localization.smallSender_compl_le
#print axioms Journal.Localization.local_bound
#print axioms Journal.Localization.drop_tracking_bound
#print axioms Journal.Localization.retainedTracking_eq_integral
#print axioms Journal.Localization.discardedTracking_le_policyCost
