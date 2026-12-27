import Network.FormatAtlasRates
import Network.FormatMasks

namespace Network

open Set Filter MeasureTheory ProbabilityTheory
open scoped _root_.Topology NNReal

variable {A I : Type} [MeasurableSpace A] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Encodable I] [Nonempty I] {s d b r : ℕ} {S : SideInfo s}

noncomputable def formatAtlasMean (atlas : FormatSymbolAtlas A I) (μ : Measure A) : ℝ :=
  ∫ x, (atlas.rank (atlas.tag x):ℝ) ∂μ

/-- The actual array of iid symbols fits in the common intrinsic-width
    budget with exponentially high probability. Every accepted mask uses
    the real one-coordinate metadata code. -/
theorem format_atlas_block_error (atlas : FormatSymbolAtlas A I) (μ : Measure A) [IsProbabilityMeasure μ]
    (hm : Measurable atlas.tag) {m : ℝ} (hcap : ∀ᵐ x ∂μ, (atlas.rank (atlas.tag x):ℝ) ≤ m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hr : (formatAtlasMean atlas μ + δ)*d ≤ r)
    (lin : GraphLinearIndexCode S r b) (hlin : GraphLinearExact lin) :
    let f := formatMetadataCode (fun (x : Fin s → Fin d → A) i k => atlas.tag (x i k))
      (fun mask => formatAtlasMaskCharts atlas mask r) lin
    (Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ))).real
      {x | ¬ ∀ i, f.decode i (f.send x,fun j => x j) = x i} ≤
      s * Real.exp (-(δ*d)^2 / (2*d*((‖m‖₊:ℝ)/2)^2)) := by
  intro f
  let D := Measure.pi (fun _ : Fin d => μ)
  let ν := Measure.pi (fun _ : Fin s => D)
  let X (x : A) : ℝ := atlas.rank (atlas.tag x)
  let Y (x : A) := m-X x
  let u := formatAtlasMean atlas μ
  let Bad : Set (Fin d → A) := {x | (u+δ)*d < ∑ k, X (x k)}
  have hX : Measurable X := (measurable_of_countable (fun i : I => (atlas.rank i:ℝ))).comp hm
  have hY : Measurable Y := measurable_const.sub hX
  have hYn : ∀ᵐ x ∂μ, Y x ∈ Icc 0 m := by
    filter_upwards [hcap] with x hx
    exact ⟨sub_nonneg.mpr hx, sub_le_self _ (Nat.cast_nonneg _)⟩
  have hI : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable m (hcap.mono fun x hx =>
    ((Real.norm_of_nonneg (Nat.cast_nonneg _)) : ‖X x‖ = X x).trans_le hx)
  have hmean : ∫ x,Y x ∂μ = m-u := by
    change ∫ x, (fun _ : A => m) x-X x ∂μ = m-u
    rw [integral_sub (integrable_const _) hI]
    simp [u, X, formatAtlasMean]
  have hYmean (k : Fin d) : ∫ x, Y (x k) ∂D = m-u := by
    calc
      _ = ∫ y, Y y ∂D.map (Function.eval k) :=
        (integral_map (measurable_pi_apply k).aemeasurable hY.aestronglyMeasurable).symm
      _ = _ := by rw [(measurePreserving_eval (fun _ : Fin d => μ) k).map_eq,hmean]
  have hYn' (k : Fin d) : ∀ᵐ x ∂D, Y (x k) ∈ Icc 0 m :=
    (measurePreserving_eval (fun _ : Fin d => μ) k).quasiMeasurePreserving.ae hYn
  have htail := format_dimension_lower_tail D (fun k x => Y (x k)) m (m-u) (m-u-δ)
    (sub_le_self _ hδ) (iIndepFun_pi fun _ => hY.aemeasurable)
    (fun k => (hY.comp (measurable_pi_apply k)).aemeasurable) hYn' hYmean
  have heq : Bad = {x | ∑ k, Y (x k) < (m-u-δ)*d} := by
    ext x
    change (u+δ)*d < ∑ k, X (x k) ↔ _
    simp only [mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith only [h]
  have hBad : D.real Bad ≤ Real.exp (-(δ*d)^2 / (2*d*((‖m‖₊:ℝ)/2)^2)) := by
    rw [heq]
    simpa only [sub_sub_cancel] using htail
  have hmeasureBad : MeasurableSet Bad := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun k _ => hX.comp (measurable_pi_apply k))
  have hsub : {x | ¬ ∀ i, f.decode i (f.send x,fun j => x j) = x i} ⊆
      ⋃ i, Function.eval i ⁻¹' Bad := by
    intro x hx
    by_contra hn
    apply hx
    apply format_atlas_index_exact atlas lin hlin x
    intro i
    have hh : (∑ k, X (x i k)) ≤ (u+δ)*d := le_of_not_gt fun he =>
      hn (mem_iUnion.mpr ⟨i,he⟩)
    have ht := hh.trans hr
    dsimp only [X] at ht
    exact_mod_cast ht
  calc
    _ ≤ ν.real (⋃ i, Function.eval i ⁻¹' Bad) := measureReal_mono hsub
    _ ≤ ∑ i, ν.real (Function.eval i ⁻¹' Bad) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin s, Real.exp (-(δ*d)^2 / (2*d*((‖m‖₊:ℝ)/2)^2)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [(measurePreserving_eval (fun _ : Fin s => D) i).measureReal_preimage hmeasureBad.nullMeasurableSet]
      exact hBad
    _ = _ := by simp [nsmul_eq_mul]

#print axioms Network.format_atlas_block_error

/-- Growing-block chart packing at every positive slack above the mean
    intrinsic dimension. The decoder uses the actual raw authorized side
    groups and the metadata mask selected by the Borel sender. -/
theorem format_atlas_success_rate_with (atlas : FormatSymbolAtlas A I) (μ : Measure A) [IsProbabilityMeasure μ]
    (htag : Measurable atlas.tag) (hp : ∀ i, Measurable (atlas.pack i))
    {m : ℝ} (hm : 0 < m) (hcap : ∀ᵐ x ∂μ, (atlas.rank (atlas.tag x):ℝ) ≤ m)
    {δ : ℝ} (hδ : 0 < δ) {ℓ c : ℕ} (hℓ : 0 < ℓ)
    (lin : GraphLinearIndexCode S ℓ c) (hlin : GraphLinearExact lin)
    (OK : ∀ {d b}, IndexCode S d b A ℝ → Prop)
    (hOK : ∀ d r b (lin : GraphLinearIndexCode S r b), OK (formatMetadataCode
      (fun (x : Fin s → Fin d → A) i j => atlas.tag (x i j))
      (fun mask => formatAtlasMaskCharts atlas mask r) lin)) :
    ∃ (D B : ℕ → ℕ) (g : ∀ n, IndexCode S (D n) (B n) A ℝ),
      Tendsto D atTop atTop ∧ (∀ n, Measurable (g n).send) ∧
      (∀ n, OK (g n)) ∧
      Tendsto (fun n => (Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin (D n) => μ))).real
        {x | ¬ ∀ i, (g n).decode i ((g n).send x,fun j => x j) = x i}) atTop (𝓝 0) ∧
      Tendsto (fun n => (B n:ℝ)/(D n:ℝ)) atTop
        (𝓝 ((formatAtlasMean atlas μ + δ)*((c:ℝ)/ℓ))) := by
  let a := formatAtlasMean atlas μ+δ
  have ha : 0 ≤ a := add_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) hδ.le
  let D (n : ℕ) := (n+1)*ℓ
  let k (n : ℕ) := ⌈a*((n:ℝ)+1)⌉₊
  let B (n : ℕ) := 1+k n*c
  have hrep (n : ℕ) := format_linear_parallel lin hlin (k n)
  choose base hbase using hrep
  let g (n : ℕ) : IndexCode S (D n) (B n) A ℝ :=
    formatMetadataCode (fun x i j => atlas.tag (x i j))
      (fun mask => formatAtlasMaskCharts atlas mask (k n*ℓ)) (base n)
  have hD : Tendsto D atTop atTop := tendsto_atTop_mono
    (fun n => (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hℓ)) tendsto_id
  refine ⟨D,B,g,hD,fun n => format_atlas_index_measurable atlas htag hp (base n),
    fun n => hOK _ _ _ (base n),?_,?_⟩
  · let c₀ := δ^2/(2*(m/2)^2)
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    have hT := Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop.comp hD).const_mul_atTop_of_neg (neg_neg_of_pos hc₀))
    have hT' := hT.const_mul (s:ℝ)
    simp only [mul_zero] at hT'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT'
      (fun _ => measureReal_nonneg)
    intro n
    have hw : a*(D n:ℝ) ≤ (k n*ℓ:ℕ) := by
      push_cast
      dsimp only [D]
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    have hb := format_atlas_block_error atlas μ htag hcap hδ.le hw (base n) (hbase n)
    have hdn : (0:ℝ) < D n := by exact_mod_cast Nat.mul_pos (Nat.succ_pos n) hℓ
    have hcalc : -(δ*(D n:ℝ))^2 / (2*(D n:ℝ)*((‖m‖₊:ℝ)/2)^2) = -c₀*(D n:ℝ) := by
      rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos hm]
      dsimp [c₀]
      field_simp
    simpa only [Function.comp_apply,hcalc] using hb
  · have hL : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
    have hε : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hK : Tendsto (fun n : ℕ => (k n:ℝ)/((n:ℝ)+1)) atTop (𝓝 a) := by
      have hup := hε.const_add a
      rw [add_zero] at hup
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      · intro n
        apply (le_div_iff₀ (by positivity)).mpr
        exact Nat.le_ceil _
      · intro n
        have hN : 0 < (n:ℝ)+1 := by positivity
        apply (div_le_iff₀ hN).mpr
        rw [add_mul, div_mul_cancel₀ _ hN.ne']
        exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ a*((n:ℝ)+1))).le
    have hR := (hε.mul_const (1/(ℓ:ℝ))).add (hK.mul_const ((c:ℝ)/ℓ))
    simp only [zero_mul, zero_add] at hR
    apply hR.congr
    intro n
    have hN : 0 < (n:ℝ)+1 := by positivity
    dsimp [B,D]
    push_cast
    field_simp

theorem format_atlas_success_rate (atlas : FormatSymbolAtlas A I) (μ : Measure A) [IsProbabilityMeasure μ]
    (htag : Measurable atlas.tag) (hp : ∀ i, Measurable (atlas.pack i))
    {m : ℝ} (hm : 0 < m) (hcap : ∀ᵐ x ∂μ, (atlas.rank (atlas.tag x):ℝ) ≤ m)
    {δ : ℝ} (hδ : 0 < δ) {ℓ c : ℕ} (hℓ : 0 < ℓ)
    (lin : GraphLinearIndexCode S ℓ c) (hlin : GraphLinearExact lin) :
    ∃ (D B : ℕ → ℕ) (g : ∀ n, IndexCode S (D n) (B n) A ℝ),
      Tendsto D atTop atTop ∧ (∀ n, Measurable (g n).send) ∧
      Tendsto (fun n => (Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin (D n) => μ))).real
        {x | ¬ ∀ i, (g n).decode i ((g n).send x,fun j => x j) = x i}) atTop (𝓝 0) ∧
      Tendsto (fun n => (B n:ℝ)/(D n:ℝ)) atTop
        (𝓝 ((formatAtlasMean atlas μ + δ)*((c:ℝ)/ℓ))) := by
  obtain ⟨D,B,g,hD,hg,_,he,hr⟩ := format_atlas_success_rate_with atlas μ htag hp hm hcap hδ hℓ lin hlin
    (fun {_ _} _ => True) (fun _ _ _ _ => trivial)
  exact ⟨D,B,g,hD,hg,he,hr⟩

#print axioms Network.format_atlas_success_rate

end Network
