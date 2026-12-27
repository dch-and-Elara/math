import Network.FormatLawBounds

namespace Network

open Set MeasureTheory ProbabilityTheory Filter
open scoped _root_.Topology NNReal

variable {s m : ℕ} {S : SideInfo s} {D : FormatDefinability} {T : FormatLawChartTheory m D}
  {μ : Measure (Block m)} [IsProbabilityMeasure μ]

/-- Operational limits of actual codes. The broadcast rate is measured
    per vector source symbol and the simultaneous error is a block event. -/
def FormatLawLimits (D : FormatDefinability) (S : SideInfo s) (μ : Measure (Block m))
    (almostSure : Bool) : Set ℝ :=
  {r | ∃ (n b : ℕ → ℕ) (f : ∀ k, IndexCode S (n k) (b k) (Block m) ℝ),
    Tendsto n atTop atTop ∧ (∀ k, Measurable (f k).send) ∧ (∀ k, FormatLawCode D (f k)) ∧
    (if almostSure then ∀ k, ∀ᵐ x ∂formatLawBlock s (n k) μ, x ∈ formatLawWin (f k)
     else Tendsto (fun k => (formatLawBlock s (n k) μ).real (formatLawWin (f k))ᶜ) atTop (𝓝 0)) ∧
    Tendsto (fun k => (b k:ℝ)/(n k:ℝ)) atTop (𝓝 r)}

def FormatLawClosedRates (D : FormatDefinability) (S : SideInfo s) (μ : Measure (Block m))
    (almostSure : Bool) : Set ℝ :=
  closure {r | ∃ v ∈ FormatLawLimits D S μ almostSure, v ≤ r}

private theorem format_closed_budgets_eq {Q : Set ℝ} {v : ℝ}
    (hl : Q ⊆ Ici v) (hu : ∀ r > v, ∃ u ∈ Q, u ≤ r) :
    closure {r | ∃ u ∈ Q, u ≤ r} = Ici v := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_Ici
    rintro r ⟨u,hu,hur⟩
    exact (hl hu).trans hur
  · rw [← closure_Ioi]
    exact closure_mono fun r hr => hu r hr

variable (H : FormatLawRateGeometry D T) (L : FormatLayeredAtlas D T μ)

include H in
/-- Below any strict rate gap, exact block success vanishes along every
    sequence of the allowed codes. The finite bound is exponential. -/
theorem format_law_strong_converse {n b : ℕ → ℕ} (f : ∀ k, IndexCode S (n k) (b k) (Block m) ℝ)
    (hf : ∀ k, FormatLawCode D (f k)) (hn : Tendsto n atTop atTop)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < formatAtlasMean L.atlas μ * formatLinearRate S)
    (hrate : ∀ᶠ k in atTop, (b k:ℝ)/(n k:ℝ) ≤ ρ) :
    Tendsto (fun k => (formatLawBlock s (n k) μ).real (formatLawWin (f k))) atTop (𝓝 0) := by
  let linearRate := formatLinearRate S
  let mean := formatAtlasMean L.atlas μ
  have hmean : 0 ≤ mean := integral_nonneg fun _ => Nat.cast_nonneg _
  have hlinear : 0 < linearRate := lt_of_le_of_ne (format_linear_rate_nonnegative S) (by
    intro h; change ρ < mean * linearRate at hρ; rw [← h,mul_zero] at hρ; exact hρ.not_ge hρ0)
  obtain ⟨t,ht₁,ht₂⟩ := exists_between ((div_lt_iff₀ hlinear).mpr hρ)
  have ht : 0 ≤ t := (div_nonneg hρ0 hlinear.le).trans ht₁.le
  have hgap : 0 < linearRate*t-ρ := sub_pos.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hlinear).mp ht₁)
  have hnR : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hwidth : ∀ᶠ k in atTop, (b k:ℝ) < linearRate * (⌊t*n k⌋₊ : ℝ) := by
    filter_upwards [hrate, (tendsto_atTop.1 hnR) (max 1 ((linearRate+1)/(linearRate*t-ρ)))] with k hk hN
    have hnpos : 0 < (n k:ℝ) := (by norm_num : (0:ℝ)<1).trans_le ((le_max_left _ _).trans hN)
    have hb := (div_le_iff₀ hnpos).mp hk
    have hbig : linearRate+1 ≤ (linearRate*t-ρ)*n k := by
      rw [mul_comm]
      exact (div_le_iff₀ hgap).mp ((le_max_right _ _).trans hN)
    have hfl := Nat.lt_floor_add_one (t*n k)
    have hfl' := mul_lt_mul_of_pos_left hfl hlinear
    nlinarith only [hb,hbig,hfl']
  let M : ℝ := (m:ℝ)+1
  let c := (mean-t)^2/(2*(M/2)^2)
  have hM : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim := (Real.tendsto_exp_atBot.comp (hnR.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul (s:ℝ)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [hwidth, (tendsto_atTop.1 hnR) 1] with k hk hnk
  have hnk' : (0:ℝ) < n k := (by norm_num : (0:ℝ)<1).trans_le hnk
  have hb := format_law_success_bound H L (f k) (hf k) ht ht₂ hk
  have he : -((mean-t)*(n k:ℝ))^2/(2*(n k:ℝ)*((‖M‖₊:ℝ)/2)^2) = -c*(n k:ℝ) := by
    rw [coe_nnNorm,Real.norm_eq_abs,abs_of_pos hM]
    dsimp only [c]
    field_simp
  exact hb.trans_eq (by rw [he]; rfl)

omit [IsProbabilityMeasure μ] in
private theorem format_law_limit_nonnegative {q : ℝ} {a : Bool}
    (hq : q ∈ FormatLawLimits D S μ a) : 0 ≤ q := by
  obtain ⟨n,b,f,hn,hs,hc,he,hr⟩ := hq
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hr fun n => by positivity

include H in
private theorem format_law_success_lower :
    FormatLawLimits D S μ false ⊆ Ici (formatAtlasMean L.atlas μ * formatLinearRate S) := by
  intro q hq
  have hq0 := format_law_limit_nonnegative hq
  obtain ⟨n,b,f,hn,hs,hc,he,hr⟩ := hq
  change _ ≤ q
  by_contra! h
  obtain ⟨ρ,hqρ,hρ⟩ := exists_between h
  have hb := format_law_strong_converse H L f hc hn (hq0.trans hqρ.le) hρ
    ((hr.eventually (gt_mem_nhds hqρ)).mono fun _ hk => hk.le)
  have hl := hb.add he
  simp only [zero_add] at hl
  have hh : (1:ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun k => by
    have hU := measureReal_union_le (μ := formatLawBlock s (n k) μ)
      (formatLawWin (f k)) (formatLawWin (f k))ᶜ
    simpa using hU)
  norm_num at hh

include H in
private theorem format_law_ae_lower :
    FormatLawLimits D S μ true ⊆ Ici ((formatLawTop L:ℝ) * formatLinearRate S) := by
  rintro q ⟨n,b,f,hn,hs,hc,he,hr⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr
  filter_upwards [(tendsto_atTop.1 hn) 1] with k hk
  have hnd : 0 < (n k:ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ hnd).mpr
  have hw := format_law_ae_width H L (f k) (hc k) (he k)
  push_cast at hw
  linarith only [hw]

include H in
omit [IsProbabilityMeasure μ] in
private theorem format_law_metadata_allowed (n r b : ℕ) (lin : GraphLinearIndexCode S r b) :
    FormatLawCode D (formatMetadataCode
      (fun (x : Fin s → Fin n → Block m) i j => L.atlas.tag (x i j))
      (fun mask => formatAtlasMaskCharts L.atlas mask r) lin) :=
  fun i => format_atlas_metadata_piecewise D H.constant L.atlas L.pack_definable
    L.unpack_definable lin (H.linear lin) i (H.metadata i)

include H in
private theorem format_law_success_upper (q : ℝ)
    (hq : formatAtlasMean L.atlas μ * formatLinearRate S < q) :
    ∃ v ∈ FormatLawLimits D S μ false, v ≤ q := by
  let u := formatAtlasMean L.atlas μ
  let linearRate := formatLinearRate S
  have hu : 0 ≤ u := integral_nonneg fun _ => Nat.cast_nonneg _
  have hl : 0 ≤ linearRate := format_linear_rate_nonnegative S
  let ε := min 1 ((q-u*linearRate)/(2*(u+linearRate+1)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hq) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (2*(u+linearRate+1)) ≤ q-u*linearRate := (le_div_iff₀ (show 0 < 2*(u+linearRate+1) by positivity)).mp (min_le_right 1 _)
  have hproduct : (u+ε)*(linearRate+ε) < q := by
    have hgap : u*linearRate < q := hq
    have he := mul_le_mul_of_nonneg_left hε1 hε.le
    nlinarith only [hgap,hε2,he]
  obtain ⟨d,b,hd,⟨lin,hlin⟩,hb⟩ := format_linear_rate_approx S (lt_add_of_pos_right linearRate hε)
  obtain ⟨n,w,f,hn,hs,hc,he,hr⟩ := format_atlas_success_rate_with L.atlas μ L.tag_measurable
    L.pack_measurable (m := (m:ℝ)+1) (by positivity)
    (ae_of_all _ fun x => (Nat.cast_le.mpr (L.rank_le _)).trans (by linarith))
    hε hd lin hlin (fun {_ _} g => FormatLawCode D g) (format_law_metadata_allowed H L)
  refine ⟨_,⟨n,w,f,hn,hs,hc,he,hr⟩,?_⟩
  exact (mul_le_mul_of_nonneg_left hb.le (add_nonneg hu hε.le)).trans hproduct.le

include H in
private theorem format_law_ae_upper (q : ℝ) (hq : (formatLawTop L:ℝ) * formatLinearRate S < q) :
    ∃ v ∈ FormatLawLimits D S μ true, v ≤ q := by
  let u : ℝ := formatLawTop L
  let linearRate := formatLinearRate S
  let ε := (q-u*linearRate)/(u+1)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hq) (by positivity)
  have hproduct : u*(linearRate+ε) ≤ q := by
    have hh : ε*(u+1) = q-u*linearRate := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,hε]
  obtain ⟨d,b,hd,⟨lin,hlin⟩,hb⟩ := format_linear_rate_approx S (lt_add_of_pos_right linearRate hε)
  obtain ⟨n,w,f,hn,hs,hc,he,hr⟩ := format_atlas_ae_rate_with L.atlas μ L.tag_measurable
    L.pack_measurable hd (format_law_top_ae L) lin hlin
    (fun {_ _} g => FormatLawCode D g) (format_law_metadata_allowed H L)
  refine ⟨_,⟨n,w,f,hn,hs,hc,he,hr⟩,?_⟩
  exact (mul_le_mul_of_nonneg_left hb.le hu).trans hproduct

include H in
/-- The two closed rates for the actual law and actual piecewise definable
    central index codes built from its maximal layers. -/
theorem format_law_closed_rates :
    FormatLawClosedRates D S μ false = Ici (formatAtlasMean L.atlas μ * formatLinearRate S) ∧
    FormatLawClosedRates D S μ true = Ici ((formatLawTop L:ℝ) * formatLinearRate S) :=
  ⟨format_closed_budgets_eq (format_law_success_lower H L) (format_law_success_upper H L),
    format_closed_budgets_eq (format_law_ae_lower H L) (format_law_ae_upper H L)⟩

/-- Start from the source law and geometric inputs, build its maximal
    layers and chart selector, then identify both closed operational rates. -/
theorem format_maximal_layers_closed_rates (S : SideInfo s)
    (H : FormatLawRateGeometry D T) (μ : Measure (Block m)) [IsProbabilityMeasure μ] :
    ∃ L : FormatLayeredAtlas D T μ,
    FormatLawClosedRates D S μ false = Ici (formatAtlasMean L.atlas μ * formatLinearRate S) ∧
    FormatLawClosedRates D S μ true = Ici ((formatLawTop L:ℝ) * formatLinearRate S) := by
  obtain ⟨L⟩ := format_maximal_layers_to_atlas D T μ
  exact ⟨L,format_law_closed_rates H L⟩

#print axioms Network.format_law_strong_converse
#print axioms Network.format_maximal_layers_closed_rates

end Network
