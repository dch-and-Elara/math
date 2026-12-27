import Network.FormatCompactRate

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

/-- The actual signed floor alphabet on a bounded interval, translated by
    a deterministic integer. The finite cap plays no role on the interval. -/
noncomputable def formatIntervalFloorLabel (l w a x : ℝ) : Fin (⌈a*w+1⌉₊+1) :=
  ⟨min ⌈a*w+1⌉₊ (⌊a*x⌋-⌊a*l⌋).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem format_interval_floor_measurable (l w a : ℝ) : Measurable (formatIntervalFloorLabel l w a) := by
  let f (z : ℤ) : Fin (⌈a*w+1⌉₊+1) :=
    ⟨min ⌈a*w+1⌉₊ (z-⌊a*l⌋).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩
  exact (measurable_of_countable f).comp (measurable_const.mul measurable_id).floor

theorem format_interval_floor_value {l w a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc l (l+w)) :
    ((formatIntervalFloorLabel l w a x).val : ℤ) = ⌊a*x⌋-⌊a*l⌋ := by
  have hle : ⌊a*l⌋ ≤ ⌊a*x⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left hx.1 ha)
  have hnon : (0:ℤ) ≤ ⌊a*x⌋-⌊a*l⌋ := sub_nonneg.mpr hle
  have htop : (⌊a*x⌋-⌊a*l⌋ : ℤ) ≤ (⌈a*w+1⌉₊ : ℤ) := by
    have hp := mul_le_mul_of_nonneg_left hx.2 ha
    have ht : ((⌊a*x⌋-⌊a*l⌋ : ℤ):ℝ) ≤ (⌈a*w+1⌉₊:ℝ) := by
      push_cast
      linarith only [hp, Int.floor_le (a*x), Int.lt_floor_add_one (a*l), Nat.le_ceil (a*w+1)]
    exact_mod_cast ht
  have hsub : (⌊a*x⌋-⌊a*l⌋ : ℤ).toNat ≤ ⌈a*w+1⌉₊ := by omega
  change ((min ⌈a*w+1⌉₊ (⌊a*x⌋-⌊a*l⌋ : ℤ).toNat : ℕ) : ℤ) = _
  rw [min_eq_right hsub, Int.toNat_of_nonneg hnon]

noncomputable def formatIntervalFloorEntropy (μ : Measure ℝ) (l w a : ℝ) : ℝ :=
  shannonBits (atomMass μ (formatIntervalFloorLabel l w a))

noncomputable def formatIntervalUpperInfoDimension (μ : Measure ℝ) (l w : ℝ) : ℝ :=
  limsup (fun a : ℝ => formatIntervalFloorEntropy μ l w a / Real.logb 2 a) atTop

theorem format_affine_floor_entropy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (l : ℝ) {w a : ℝ} (hw : 0 < w) (ha : 0 < a) :
    |formatIntervalFloorEntropy (μ.map fun x => l+w*x) l w a - formatFloorEntropy μ (a*w)| ≤ Real.logb 2 4 := by
  let h (x : ℝ) := l+w*x
  let P := formatIntervalFloorLabel l w a ∘ h
  let Q := formatFloorLabel (a*w)
  have hh : Measurable h := measurable_const.add (measurable_const.mul measurable_id)
  have hP : Measurable P := (format_interval_floor_measurable _ _ _).comp hh
  have hQ : Measurable Q := formatFloorLabel_measurable _
  have hr : 0 < a*w := mul_pos ha hw
  let u := a*l - ((⌊a*l⌋ : ℤ):ℝ)
  have hbP (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ((P x).val:ℝ) ≤ (a*w)*x+u ∧
      (a*w)*x+u ≤ (P x).val+1 := by
    have hs : h x ∈ Icc l (l+w) := by
      refine ⟨?_,?_⟩
      · dsimp [h]; linarith only [mul_nonneg hw.le hx.1]
      · dsimp [h]; linarith only [mul_le_of_le_one_right hw.le hx.2]
    have he : ((P x).val:ℝ) = (⌊a*h x⌋ : ℤ) - (⌊a*l⌋ : ℤ) := by
      exact_mod_cast format_interval_floor_value ha.le hs
    rw [he]
    have hcalc : (a*w)*x+u = a*h x - (⌊a*l⌋:ℤ) := by dsimp only [h,u]; ring
    rw [hcalc]
    exact ⟨sub_le_sub_right (Int.floor_le _) _, by linarith only [Int.lt_floor_add_one (a*h x)]⟩
  have hbQ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ((Q x).val:ℝ) ≤ (a*w)*x ∧ (a*w)*x ≤ (Q x).val+1 := by
    change ((formatFloorLabel (a*w) x).val:ℝ) ≤ _ ∧ _ ≤ _
    rw [formatFloorLabel_value hr.le hx]
    exact ⟨Nat.floor_le (mul_nonneg hr.le hx.1), (Nat.lt_floor_add_one _).le⟩
  have hmass (i : Fin (⌈a*w+1⌉₊+1)) : atomMass (μ.map h) (formatIntervalFloorLabel l w a) i = atomMass μ P i := by
    unfold atomMass
    rw [Measure.map_apply hh ((format_interval_floor_measurable _ _ _) (measurableSet_singleton i))]
    rfl
  have hE : formatIntervalFloorEntropy (μ.map h) l w a = shannonBits (atomMass μ P) := by
    unfold formatIntervalFloorEntropy
    rw [funext hmass]
  change |formatIntervalFloorEntropy (μ.map h) l w a - shannonBits (atomMass μ Q)| ≤ _
  rw [hE, abs_sub_le_iff]
  refine ⟨?_,?_⟩
  · apply sub_le_iff_le_add.mpr
    rw [add_comm (Real.logb 2 4)]
    exact format_entropy_compare_shifted_bins μ hμ P Q hP hQ hr.le hr (by linarith only [hr])
      (c := u) (t := 0) hbP (by simpa only [add_zero] using hbQ)
  · apply sub_le_iff_le_add.mpr
    rw [add_comm (Real.logb 2 4)]
    exact format_entropy_compare_shifted_bins μ hμ Q P hQ hP hr.le hr (by linarith only [hr])
      (c := 0) (t := u) (by simpa only [add_zero] using hbQ) hbP

#print axioms Network.format_interval_floor_value
#print axioms Network.format_affine_floor_entropy

private theorem format_floor_ratio_eventually_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᶠ a : ℝ in atTop, 0 ≤ formatFloorEntropy μ a / Real.logb 2 a ∧
      formatFloorEntropy μ a / Real.logb 2 a ≤ 2 := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with a ha
  have ha' : 1 < a := (by norm_num : (1:ℝ)<2).trans_le ha
  have hlog : 0 < Real.logb 2 a := Real.logb_pos (by norm_num) ha'
  have hcap : ((⌈a⌉₊+1 : ℕ):ℝ) ≤ a^2 := by
    push_cast
    nlinarith only [(Nat.ceil_lt_add_one (by linarith : 0 ≤ a)).le,ha,
      mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ a+1 by linarith)]
  have h := negMulLog_sum_le_log_card (Finset.univ : Finset (Fin (⌈a⌉₊+1)))
    (atomMass μ (formatFloorLabel a)) (fun i _ => atomMass_nonneg _ _ i)
    (atomMass_sum μ (formatFloorLabel_measurable a))
  have hH : formatFloorEntropy μ a ≤ Real.logb 2 (((⌈a⌉₊+1 : ℕ):ℝ)) := by
    unfold formatFloorEntropy shannonBits shannon Real.logb
    exact div_le_div_of_nonneg_right (by simpa only [Finset.card_univ, Fintype.card_fin] using h)
      (Real.log_pos (by norm_num)).le
  refine ⟨div_nonneg (formatFloorEntropy_nonneg μ _) hlog.le, (div_le_iff₀ hlog).mpr (hH.trans ?_)⟩
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hcap
  rwa [Real.logb_pow, Nat.cast_ofNat] at he

theorem format_affine_information_dimension (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (l : ℝ) {w : ℝ} (hw : 0 < w) :
    formatIntervalUpperInfoDimension (μ.map fun x => l+w*x) l w = formatUpperInfoDimension μ := by
  let H (a : ℝ) := formatIntervalFloorEntropy (μ.map fun x => l+w*x) l w a
  let V (a : ℝ) := formatFloorEntropy μ a / Real.logb 2 a
  let u (a : ℝ) := H a / Real.logb 2 a
  let v (a : ℝ) := V (a*w)
  have ht : Tendsto (fun a : ℝ => a*w) atTop atTop := (tendsto_mul_const_atTop_of_pos hw).2 tendsto_id
  have ht' : Tendsto (fun a : ℝ => a/w) atTop atTop := (tendsto_div_const_atTop_of_pos hw).2 tendsto_id
  have hVB : ∀ᶠ a : ℝ in atTop, 0 ≤ V a ∧ V a ≤ 2 := format_floor_ratio_eventually_bounded μ
  have hvB : ∀ᶠ a : ℝ in atTop, 0 ≤ v a ∧ v a ≤ 2 := ht.eventually hVB
  have hBound {f : ℝ → ℝ} (h : ∀ᶠ a in atTop, 0 ≤ f a ∧ f a ≤ 2) :
      (atTop : Filter ℝ).IsCoboundedUnder (· ≤ ·) f ∧ (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) f :=
    ⟨isCoboundedUnder_le_of_eventually_le _ (h.mono fun _ ha => ha.1), ⟨2,h.mono fun _ ha => ha.2⟩⟩
  have hV : limsup v atTop = limsup V atTop := by
    apply le_antisymm
    · refine (limsup_le_iff' (hBound hvB).1 (hBound hvB).2).2 fun y hy => ?_
      exact (ht.eventually (eventually_lt_of_limsup_lt hy (hBound hVB).2)).mono fun _ h => h.le
    · refine (limsup_le_iff' (hBound hVB).1 (hBound hVB).2).2 fun y hy => ?_
      have he := ht'.eventually (eventually_lt_of_limsup_lt hy (hBound hvB).2)
      filter_upwards [he] with a ha
      change v (a/w) < y at ha
      simpa only [v,div_mul_cancel₀ _ hw.ne'] using ha.le
  let K := Real.logb 2 4 + 2*|Real.logb 2 w|
  have hC : ∀ᶠ a : ℝ in atTop, |u a-v a| ≤ K / Real.logb 2 a := by
    filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually (eventually_gt_atTop (1:ℝ)),hvB] with a ha hat hv
    have hp := Real.logb_pos (by norm_num : (1:ℝ)<2) ha
    have hp' := Real.logb_pos (by norm_num : (1:ℝ)<2) hat
    have hlog : Real.logb 2 (a*w) = Real.logb 2 a + Real.logb 2 w := Real.logb_mul (by linarith : a ≠ 0) hw.ne'
    have hE := format_affine_floor_entropy μ hμ l hw (by linarith : 0 < a)
    have hEq : u a-v a = (H a - formatFloorEntropy μ (a*w) + v a*Real.logb 2 w)/Real.logb 2 a := by
      have he : v a * Real.logb 2 (a*w) = formatFloorEntropy μ (a*w) := by
        dsimp [v,V]
        exact div_mul_cancel₀ _ hp'.ne'
      apply (eq_div_iff hp.ne').mpr
      dsimp [u]
      rw [sub_mul, div_mul_cancel₀ _ hp.ne']
      rw [hlog, mul_add] at he
      nlinarith only [he]
    rw [hEq, abs_div, abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hv.1]
      exact add_le_add hE (mul_le_mul_of_nonneg_right hv.2 (abs_nonneg _)))
  have hsmall : ∀ ε > 0, ∀ᶠ a : ℝ in atTop, |u a-v a| < ε := by
    intro ε hε
    have hT := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).const_div_atTop K
    exact (hC.and (hT.eventually (gt_mem_nhds hε))).mono fun _ h => h.1.trans_lt h.2
  have huB : ∀ᶠ a : ℝ in atTop, -1 ≤ u a ∧ u a ≤ 3 := by
    filter_upwards [hvB,hsmall 1 zero_lt_one] with a hv h
    have h' := abs_lt.mp h
    exact ⟨by linarith only [hv.1,h'.1],by linarith only [hv.2,h'.2]⟩
  have huC : (atTop : Filter ℝ).IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_eventually_le _ (huB.mono fun _ h => h.1)
  have huU : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) u := ⟨3,huB.mono fun _ h => h.2⟩
  change limsup u atTop = limsup V atTop
  rw [← hV]
  apply le_antisymm
  · refine (limsup_le_iff' huC huU).2 fun y hy => ?_
    obtain ⟨z,hz,hzy⟩ := exists_between hy
    filter_upwards [eventually_lt_of_limsup_lt hz (hBound hvB).2,hsmall (y-z) (sub_pos.mpr hzy)] with a hv h
    linarith only [hv,(abs_lt.mp h).2]
  · refine (limsup_le_iff' (hBound hvB).1 (hBound hvB).2).2 fun y hy => ?_
    obtain ⟨z,hz,hzy⟩ := exists_between hy
    filter_upwards [eventually_lt_of_limsup_lt hz huU,hsmall (y-z) (sub_pos.mpr hzy)] with a hu h
    linarith only [hu,(abs_lt.mp h).1]

theorem format_signed_compact_RMS_rate {s : ℕ} (S : SideInfo s) (hs : 0 < s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0)
    (l : ℝ) (w : NNReal) (hw : 0 < w) :
    closure (FormatIndexRMSLimitsOn S (Icc l (l+(w:ℝ))) (μ.map fun x => l+(w:ℝ)*x)) =
      Ici (formatIntervalUpperInfoDimension (μ.map fun x => l+(w:ℝ)*x) l w * formatBinaryInf S) := by
  rw [format_affine_information_dimension μ hμ l (by exact_mod_cast hw)]
  exact format_affine_RMS_rate S hs μ hμ l w hw

/-- The RMS formula on the original compact scalar interval, including
    negative coordinates. The probability input is the original raw law. -/
theorem format_compact_interval_RMS_rate {s : ℕ} (S : SideInfo s) (hs : 0 < s)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (l : ℝ) (w : NNReal) (hw : 0 < w)
    (hν : ν (Icc l (l+(w:ℝ)))ᶜ = 0) :
    closure (FormatIndexRMSLimitsOn S (Icc l (l+(w:ℝ))) ν) =
      Ici (formatIntervalUpperInfoDimension ν l w * formatBinaryInf S) := by
  let h (x : ℝ) := l+(w:ℝ)*x
  let g (x : ℝ) := (x-l)/(w:ℝ)
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hg : Measurable g := (measurable_id.sub_const l).div_const _
  have hh : Measurable h := measurable_const.add (measurable_const.mul measurable_id)
  let μ := ν.map g
  have : IsProbabilityMeasure μ := ⟨by
    change ν.map g univ = 1
    rw [Measure.map_apply hg MeasurableSet.univ]
    simp⟩
  have hμ : μ (Icc (0:ℝ) 1)ᶜ = 0 := by
    change ν.map g (Icc (0:ℝ) 1)ᶜ = 0
    rw [Measure.map_apply hg measurableSet_Icc.compl]
    apply measure_mono_null _ hν
    intro x hx he
    have hlow : 0 ≤ g x := div_nonneg (sub_nonneg.mpr he.1) hw'.le
    have hupper : g x ≤ 1 := (div_le_iff₀ hw').mpr (by linarith only [he.2])
    exact hx ⟨hlow,hupper⟩
  have hmap : μ.map h = ν := by
    change (ν.map g).map h = ν
    rw [Measure.map_map hh hg]
    have he : h ∘ g = id := by
      funext x
      dsimp only [Function.comp_apply, g,h,id_eq]
      rw [mul_comm (w:ℝ), div_mul_cancel₀ _ hw'.ne']
      ring
    rw [he, Measure.map_id]
  have hrate := format_signed_compact_RMS_rate S hs μ hμ l w hw
  change closure (FormatIndexRMSLimitsOn S (Icc l (l+(w:ℝ))) (μ.map h)) =
    Ici (formatIntervalUpperInfoDimension (μ.map h) l w * formatBinaryInf S) at hrate
  rwa [hmap] at hrate

#print axioms Network.format_affine_information_dimension
#print axioms Network.format_compact_interval_RMS_rate

end Network
