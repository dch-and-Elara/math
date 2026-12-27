import Network.FormatReplacement
import Network.FormatFanoRMS

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

private def formatClip (l u x : ℝ) : ℝ := max (min x u) l

private theorem format_clip_lipschitz (l u : ℝ) : LipschitzWith 1 (formatClip l u) :=
  (LipschitzWith.id.min_const u).max_const l

private theorem format_clip_mem {l u : ℝ} (h : l ≤ u) (x : ℝ) :
    formatClip l u x ∈ Icc l u := ⟨le_max_right _ _, max_le (min_le_right _ _) h⟩

private theorem format_clip_eq {l u x : ℝ} (h : x ∈ Icc l u) : formatClip l u x = x := by
  simp only [formatClip, min_eq_left h.2, max_eq_left h.1]

/-- Coordinates given by clipped finite cone envelopes. On the actual
    finite real sup-norm ports, these are continuous piecewise-affine
    formulas using only real affine functions, minima, and maxima. -/
structure FormatClippedCones (X : Type) [PseudoMetricSpace X] where
  centers : Finset X
  nonempty : centers.Nonempty
  height : X → ℝ
  slope : NNReal
  lo : ℝ
  hi : ℝ

noncomputable def FormatClippedCones.eval {X : Type} [PseudoMetricSpace X]
    (q : FormatClippedCones X) (x : X) : ℝ :=
  formatClip q.lo q.hi (q.centers.inf' q.nonempty (fun z => q.height z + (q.slope:ℝ)*dist x z))

theorem FormatClippedCones.lipschitz {X : Type} [PseudoMetricSpace X]
    (q : FormatClippedCones X) : LipschitzWith q.slope q.eval := by
  let h (x : X) := q.centers.inf' q.nonempty (fun z => q.height z + (q.slope:ℝ)*dist x z)
  have hh (x y : X) : h x ≤ h y+(q.slope:ℝ)*dist x y := by
    obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_inf' q.nonempty (fun z => q.height z + (q.slope:ℝ)*dist y z)
    have h₁ : h x ≤ q.height z + (q.slope:ℝ)*dist x z := Finset.inf'_le _ hz
    have h₂ := mul_le_mul_of_nonneg_left (dist_triangle x y z) q.slope.coe_nonneg
    dsimp only [h]
    rw [he]
    linarith only [h₁,h₂]
  have hL : LipschitzWith q.slope h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, abs_le]
    have h₁ := hh x y
    have h₂ := hh y x
    rw [dist_comm y x] at h₂
    exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
  change LipschitzWith q.slope (fun x => formatClip q.lo q.hi (h x))
  simpa only [one_mul, Function.comp_def] using (format_clip_lipschitz q.lo q.hi).comp hL

variable {s d b : ℕ} {S : SideInfo s}

def FormatConeIndexCode (f : IndexCode S d b ℝ ℝ) : Prop :=
  (∀ k, ∃ g : FormatClippedCones (Fin s → Block d), ∀ x, f.send x k = g.eval x) ∧
  (∀ i k, ∃ g : FormatClippedCones (Block b × ((j : S i) → Block d)), ∀ z, f.decode i z k = g.eval z)

theorem format_cone_replacement {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (f : IndexCode S d b ℝ ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hb : EncoderBound f R)
    {L : NNReal} (hL : DecoderGains f L) (hf : Measurable f.send)
    (hrange : ∀ i z k, f.decode i z k ∈ Icc (0:ℝ) 1)
    {K : Set (Fin s → Block d)} (hK : IsCompact K) (hKn : K.Nonempty)
    (hsupport : ∀ x ∈ K, ∀ i k, x i k ∈ Icc (0:ℝ) 1) (hc : ContinuousOn f.send K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : IndexCode S d b ℝ ℝ, FormatConeIndexCode g ∧ Measurable g.send ∧
      EncoderBound g R ∧ DecoderGains g L ∧
      formatIndexMSE S μ g ≤ 2*formatIndexMSE S μ f + ENNReal.ofReal (2*(ε+(L:ℝ)*ε)^2) +
        (iidSource μ (fun _ : Fin s => d)) Kᶜ := by
  let B (i : Fin s) : Set (Block b × ((j : S i) → Block d)) :=
    Icc ((fun _ => -R),0) ((fun _ => R),1)
  have hBc i : IsCompact (B i) := isCompact_Icc
  have hBn i : (B i).Nonempty := ⟨0,⟨⟨fun _ => neg_nonpos.mpr hR,le_rfl⟩,⟨fun _ => hR,by intro j k; norm_num⟩⟩⟩
  have hs (k : Fin b) : ∃ q : FormatClippedCones (Fin s → Block d), q.lo = -R ∧ q.hi = R ∧
      ∀ x ∈ K, dist (q.eval x) (f.send x k) ≤ ε := by
    have hck : ContinuousOn (fun x => f.send x k) K :=
      (continuous_apply k).comp_continuousOn hc
    obtain ⟨D,A,hA,hD,hε'⟩ := format_encoder_finite_cones hK hKn hck hR
      (fun x hx => hb x (hsupport x hx) k) hε
    let q : FormatClippedCones (Fin s → Block d) := ⟨A,hA,(fun x => f.send x k),Real.toNNReal D,-R,R⟩
    refine ⟨q,rfl,rfl,fun x hx => ?_⟩
    have hmem : f.send x k ∈ Icc (-R) R := abs_le.mp (hb x (hsupport x hx) k)
    have h := (format_clip_lipschitz (-R) R).dist_le_mul
      (A.inf' hA (fun z => f.send z k + D*dist x z)) (f.send x k)
    simpa only [q, FormatClippedCones.eval, Real.coe_toNNReal _ hD, format_clip_eq hmem, NNReal.coe_one, one_mul]
      using h.trans (by simpa only [NNReal.coe_one, one_mul] using hε' x hx)
  have hd (i : Fin s) (k : Fin d) :
      ∃ q : FormatClippedCones (Block b × ((j : S i) → Block d)), q.lo = 0 ∧ q.hi = 1 ∧ q.slope = L ∧
        ∀ z ∈ B i, dist (q.eval z) (f.decode i z k) ≤ ε := by
    have hl : LipschitzWith L (fun z => f.decode i z k) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (dist_le_pi_dist _ _ k).trans ((hL i).dist_le_mul x y)
    obtain ⟨A,hA,_,happ⟩ := format_finite_cones (hBc i) (hBn i) hl hε
    let q : FormatClippedCones (Block b × ((j : S i) → Block d)) :=
      ⟨A,hA,(fun z => f.decode i z k),L,0,1⟩
    refine ⟨q,rfl,rfl,rfl,fun z hz => ?_⟩
    obtain ⟨h₁,h₂⟩ := happ z hz
    have he' : dist (A.inf' hA (fun x => f.decode i x k + (L:ℝ)*dist z x)) (f.decode i z k) ≤ ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [h₂]
    have h := (format_clip_lipschitz 0 1).dist_le_mul
      (A.inf' hA (fun x => f.decode i x k + (L:ℝ)*dist z x)) (f.decode i z k)
    simpa only [q, FormatClippedCones.eval, format_clip_eq (hrange i z k), NNReal.coe_one, one_mul]
      using h.trans (by simpa only [NNReal.coe_one, one_mul] using he')
  choose sendQ hlo hhi hsend using hs
  choose decQ hdl hdu hdL hdec using hd
  let g : IndexCode S d b ℝ ℝ := ⟨fun x k => (sendQ k).eval x, fun i z k => (decQ i k).eval z⟩
  have hm : Measurable g.send := Measurable.of_eval fun k => (sendQ k).lipschitz.continuous.measurable
  have hsender (x : Fin s → Block d) (k : Fin b) : g.send x k ∈ Icc (-R) R := by
    change (sendQ k).eval x ∈ Icc _ _
    unfold FormatClippedCones.eval
    rw [hlo,hhi]
    exact format_clip_mem (by linarith only [hR]) _
  have hclip (i : Fin s) (z) (k : Fin d) : g.decode i z k ∈ Icc (0:ℝ) 1 := by
    change (decQ i k).eval z ∈ Icc _ _
    unfold FormatClippedCones.eval
    rw [hdl,hdu]
    exact format_clip_mem zero_le_one _
  have hgL : DecoderGains g L := by
    intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (by positivity)).mpr
    intro k
    have hh := (decQ i k).lipschitz.dist_le_mul x y
    rw [hdL] at hh
    exact hh
  refine ⟨g,⟨fun k => ⟨sendQ k,fun _ => rfl⟩,fun i k => ⟨decQ i k,fun _ => rfl⟩⟩,
    hm,fun x _ k => abs_le.mpr (hsender x k),hgL,?_⟩
  apply format_replacement_mse hμ f g hL hf K hK.isClosed.measurableSet hε.le hε.le _ _ hclip
  · intro x hx
    exact (dist_pi_le_iff hε.le).mpr fun k => hsend k x hx
  · intro x hx i
    apply (dist_pi_le_iff hε.le).mpr
    intro k
    have hB : (g.send x,fun j : S i => x j) ∈ B i :=
      ⟨⟨fun k => (hsender x k).1,fun j k => (hsupport x hx j k).1⟩,
       ⟨fun k => (hsender x k).2,fun j k => (hsupport x hx j k).2⟩⟩
    exact hdec i k _ hB

#print axioms Network.format_cone_replacement

private def formatClipDecoder (f : IndexCode S d b ℝ ℝ) : IndexCode S d b ℝ ℝ :=
  ⟨f.send, fun i z k => formatClip 0 1 (f.decode i z k)⟩

private theorem format_clip_decoder_gains (f : IndexCode S d b ℝ ℝ) {L : NNReal} (hL : DecoderGains f L) :
    DecoderGains (formatClipDecoder f) L := by
  intro i
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro k
  have hh := (format_clip_lipschitz 0 1).dist_le_mul (f.decode i x k) (f.decode i y k)
  simp only [NNReal.coe_one, one_mul] at hh
  exact hh.trans ((dist_le_pi_dist _ _ k).trans ((hL i).dist_le_mul x y))

private theorem format_clip_decoder_mse (f : IndexCode S d b ℝ ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) :
    formatIndexMSE S μ (formatClipDecoder f) ≤ formatIndexMSE S μ f := by
  unfold formatIndexMSE
  apply lintegral_mono_ae
  filter_upwards [ae_supported_iid (d := fun _ : Fin s => d) measurableSet_Icc hμ] with x hx
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  let y := f.decode i (f.send x, fun j => x j) k
  have h := (format_clip_lipschitz 0 1).dist_le_mul y (x i k)
  simp only [format_clip_eq (hx i k), NNReal.coe_one, one_mul, Real.dist_eq] at h
  apply ENNReal.ofReal_le_ofReal
  change (formatClip 0 1 y - x i k)^2 ≤ (y - x i k)^2
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

def FormatConeRMSLimits (S : SideInfo s) (μ : Measure ℝ) : Set ℝ :=
  {r | ∃ (R : ℝ) (L : NNReal) (d b : ℕ → ℕ) (f : ∀ j, IndexCode S (d j) (b j) ℝ ℝ),
    0 ≤ R ∧ (∀ j, 0 < d j) ∧ Filter.Tendsto d Filter.atTop Filter.atTop ∧
    (∀ j, Measurable (f j).send ∧ EncoderBound (f j) R ∧ DecoderGains (f j) L ∧ FormatConeIndexCode (f j)) ∧
    Filter.Tendsto (fun j => formatIndexMSE S μ (f j)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun j => (b j : ℝ)/d j) Filter.atTop (𝓝 r)}

def FormatLusinRestriction (s : ℕ) (μ : Measure ℝ) : Prop :=
  ∀ (d b : ℕ) (F : (Fin s → Block d) → Block b), Measurable F → ∀ ε > (0:ℝ),
    ∃ K : Set (Fin s → Block d), IsCompact K ∧ K.Nonempty ∧ ContinuousOn F K ∧
      (∀ x ∈ K, ∀ i k, x i k ∈ Icc (0:ℝ) 1) ∧
      (iidSource μ (fun _ : Fin s => d)) Kᶜ ≤ ENNReal.ofReal ε

/-- Lusin's compact restriction is the external input. Borelness and the
    actual iid supported law are explicit. The same widths and receiver
    gains work for the finite cone approximants. -/
theorem format_cone_RMS_limits (S : SideInfo s) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0)
    (Lusin : FormatLusinRestriction s μ) :
    FormatConeRMSLimits S μ = FormatIndexRMSLimits S μ := by
  apply le_antisymm
  · rintro r ⟨R,L,d,b,f,hR,hd,hD,hf,he,hr⟩
    exact ⟨R,L,d,b,f,hR,hd,hD,fun j => ⟨(hf j).1,(hf j).2.1,(hf j).2.2.1⟩,he,hr⟩
  · rintro r ⟨R,L,d,b,f,hR,hd,hD,hf,he,hr⟩
    let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
    have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    let F (n : ℕ) := formatClipDecoder (f n)
    have hb (n : ℕ) : EncoderBound (F n) R := (hf n).2.1
    have hL (n : ℕ) : DecoderGains (F n) L := format_clip_decoder_gains _ (hf n).2.2
    have hm (n : ℕ) : Measurable (F n).send := (hf n).1
    have hc (n : ℕ) (i z k) : (F n).decode i z k ∈ Icc (0:ℝ) 1 := format_clip_mem zero_le_one _
    have hchoose (n : ℕ) : ∃ g : IndexCode S (d n) (b n) ℝ ℝ, FormatConeIndexCode g ∧
        Measurable g.send ∧ EncoderBound g R ∧ DecoderGains g L ∧
        formatIndexMSE S μ g ≤ 2*formatIndexMSE S μ (f n) + ENNReal.ofReal (2*(ε n+(L:ℝ)*ε n)^2) +
          ENNReal.ofReal (ε n) := by
      obtain ⟨K,hK,hKn,hFK,hs,hmass⟩ := Lusin (d n) (b n) (F n).send (hm n) (ε n) (hε n)
      obtain ⟨g,hform,hmg,hbg,hLg,herr⟩ := format_cone_replacement hμ (F n) hR (hb n) (hL n)
        (hm n) (hc n) hK hKn hs hFK (hε n)
      exact ⟨g,hform,hmg,hbg,hLg,herr.trans (add_le_add
        (add_le_add (mul_le_mul_right (format_clip_decoder_mse (f n) hμ) _) (le_refl _)) hmass)⟩
    choose g hform hmeas hbound hgain herr using hchoose
    refine ⟨R,L,d,b,g,hR,hd,hD,fun k => ⟨hmeas k,hbound k,hgain k,hform k⟩,?_,hr⟩
    have hT : Filter.Tendsto ε Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hE := (hT.add (hT.const_mul (L:ℝ))).pow 2 |>.const_mul (2:ℝ)
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hE
    have hA := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE
    have hB := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
    have hF := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
      (Or.inl (by simp)) he (Or.inr (by simp))
    have hsum := (hF.add hA).add hB
    simp only [mul_zero, ENNReal.ofReal_zero, add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) herr

#print axioms Network.format_cone_RMS_limits

theorem format_fano_uniform_cone_RMS (q : ℕ) (hLusin : FormatLusinRestriction (7^q) formatUnitUniform) :
    closure (FormatConeRMSLimits (fanoIndex q) formatUnitUniform) = Ici ((3:ℝ)^q) := by
  rw [format_cone_RMS_limits _ _ formatUnitUniform_supported hLusin]
  exact format_fano_uniform_RMS q

#print axioms Network.format_fano_uniform_cone_RMS

end Network
