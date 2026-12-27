import Network.FormatLawMaskLinear

namespace Network

open Set MeasureTheory ProbabilityTheory Filter
open scoped _root_.Topology NNReal

variable {s d b m : ℕ} {S : SideInfo s}

def formatLinearRates (S : SideInfo s) : Set ℝ :=
  {r | ∃ d b : ℕ, 0 < d ∧ (∃ f : GraphLinearIndexCode S d b, GraphLinearExact f) ∧ r = (b:ℝ)/d}

noncomputable def formatLinearRate (S : SideInfo s) : ℝ := sInf (formatLinearRates S)

private theorem format_linear_rates_nonempty (S : SideInfo s) : (formatLinearRates S).Nonempty := by
  let c (k : Fin 1) : Block 1 →ₗ[ℝ] ℝ := LinearMap.proj k
  let f : GraphLinearIndexCode S 1 s :=
    ⟨LinearMap.pi fun i => (c 0).comp (LinearMap.proj i),
      fun i => LinearMap.pi fun _ => (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)⟩
  refine ⟨s, 1, s, Nat.one_pos, ⟨f,?_⟩,by simp⟩
  intro x i
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

private theorem format_linear_rates_bddBelow (S : SideInfo s) : BddBelow (formatLinearRates S) := by
  refine ⟨0,?_⟩
  rintro r ⟨d,b,hd,_,rfl⟩
  positivity

theorem format_linear_rate_nonnegative (S : SideInfo s) : 0 ≤ formatLinearRate S :=
  le_csInf (format_linear_rates_nonempty S) (by rintro r ⟨d,b,hd,_,rfl⟩; positivity)

theorem format_linear_rate_le (f : GraphLinearIndexCode S d b) (hf : GraphLinearExact f) :
    formatLinearRate S*d ≤ b := by
  by_cases hd : d = 0
  · simp [hd]
  · have hdp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    apply (le_div_iff₀ hdp).mp
    exact csInf_le (format_linear_rates_bddBelow S) ⟨d,b,Nat.pos_of_ne_zero hd,⟨f,hf⟩,rfl⟩

theorem format_linear_rate_approx (S : SideInfo s) {q : ℝ} (hq : formatLinearRate S < q) :
    ∃ d b : ℕ, 0 < d ∧ (∃ f : GraphLinearIndexCode S d b, GraphLinearExact f) ∧ (b:ℝ)/d < q := by
  obtain ⟨r,⟨d,b,hd,hf,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (format_linear_rates_nonempty S) hq
  exact ⟨d,b,hd,hf,hr⟩

variable {D : FormatDefinability} {T : FormatLawChartTheory m D}
  {μ : Measure (Block m)} [IsProbabilityMeasure μ]

private theorem format_law_rank_bound_ex (L : FormatLayeredAtlas D T μ) :
    ∃ r, ∀ᵐ x ∂μ, L.atlas.rank (L.atlas.tag x) ≤ r :=
  ⟨m,ae_of_all _ fun _ => L.rank_le _⟩

/-- The least almost-everywhere upper bound on the rank. -/
noncomputable def formatLawTop (L : FormatLayeredAtlas D T μ) : ℕ := by
  classical
  exact Nat.find (format_law_rank_bound_ex L)

theorem format_law_top_ae (L : FormatLayeredAtlas D T μ) :
    ∀ᵐ x ∂μ, L.atlas.rank (L.atlas.tag x) ≤ formatLawTop L := by
  classical
  exact Nat.find_spec (format_law_rank_bound_ex L)
theorem format_law_top_pos (L : FormatLayeredAtlas D T μ) :
    μ {x | L.atlas.rank (L.atlas.tag x) = formatLawTop L} ≠ 0 := by
  classical
  intro hz
  have hne : ∀ᵐ x ∂μ, L.atlas.rank (L.atlas.tag x) ≠ formatLawTop L := ae_iff.mpr (by simpa using hz)
  have hlt : ∀ᵐ x ∂μ, L.atlas.rank (L.atlas.tag x) < formatLawTop L := by
    filter_upwards [format_law_top_ae L, hne] with x hle hne
    exact lt_of_le_of_ne hle hne
  have hpos : 0 < formatLawTop L := by
    by_contra! hn
    have hbad : ∀ᵐ x ∂μ, False := hlt.mono fun x hx => (hx.trans_le hn).not_ge (Nat.zero_le _)
    have hzμ : μ = 0 := by simpa using hbad
    have hpμ := measure_univ (μ := μ)
    simp [hzμ] at hpμ
  have he : formatLawTop L ≤ formatLawTop L - 1 :=
    Nat.find_min' (format_law_rank_bound_ex L) (hlt.mono fun _ hx => Nat.le_sub_one_of_lt hx)
  omega

theorem format_law_ae_width (H : FormatLawRateGeometry D T) (L : FormatLayeredAtlas D T μ)
    (f : IndexCode S d b (Block m) ℝ) (hf : FormatLawCode D f)
    (he : ∀ᵐ x ∂formatLawBlock s d μ, x ∈ formatLawWin f) :
    formatLinearRate S * ((formatLawTop L*d : ℕ) : ℝ) ≤ b := by
  let A := L.atlas
  let Z (x : Fin s → Fin d → Block m) i j := A.tag (x i j)
  let E : Set (Block m) := {x | A.rank (A.tag x) = formatLawTop L}
  apply format_mask_ae_width (formatLawBlock s d μ) Z (formatLawWin f) (formatMaskWidth A)
    (mem_ae_iff.mp he) _ (fun g hg => format_linear_rate_le g hg)
    (fun mask hmask => format_law_mask_linear H μ L f hf mask hmask)
  have hpos : formatLawBlock s d μ (univ.pi (fun _ => univ.pi (fun _ => E))) ≠ 0 := by
    simp only [formatLawBlock,Measure.pi_pi,Finset.prod_ne_zero_iff]
    exact fun _ _ _ _ => format_law_top_pos L
  intro hzero
  apply hpos
  apply measure_mono_null _ hzero
  intro x hx i
  change formatLawTop L*d ≤ ∑ j, A.rank (Z x i j)
  have hj (j : Fin d) : A.rank (Z x i j) = formatLawTop L := hx i (mem_univ _) j (mem_univ _)
  simp [hj, Nat.mul_comm]

private theorem format_law_rank_measurable (L : FormatLayeredAtlas D T μ) :
    Measurable (fun x => (L.atlas.rank (L.atlas.tag x):ℝ)) :=
  (measurable_of_countable (fun j : ℕ × ℕ => (L.atlas.rank j:ℝ))).comp L.tag_measurable

/-- Finite-block strong converse at any intrinsic dimension threshold
    strictly below the mean. -/
theorem format_law_success_bound (H : FormatLawRateGeometry D T) (L : FormatLayeredAtlas D T μ)
    (f : IndexCode S d b (Block m) ℝ) (hf : FormatLawCode D f)
    {t : ℝ} (ht : 0 ≤ t) (htm : t < formatAtlasMean L.atlas μ)
    (hwidth : (b:ℝ) < formatLinearRate S * (⌊t*d⌋₊ : ℝ)) :
    (formatLawBlock s d μ).real (formatLawWin f) ≤
      s * Real.exp (-((formatAtlasMean L.atlas μ-t)*d)^2 /
        (2*d*((‖((m:ℝ)+1)‖₊:ℝ)/2)^2)) := by
  let A := L.atlas
  let Z (x : Fin s → Fin d → Block m) i j := A.tag (x i j)
  let X (x : Block m) : ℝ := A.rank (A.tag x)
  let W := Measure.pi (fun _ : Fin d => μ)
  let ν := formatLawBlock s d μ
  let Bad : Set (Fin d → Block m) := {x | ∑ j, X (x j) < t*d}
  have hX : Measurable X := format_law_rank_measurable L
  have hw := format_mask_width_exclusion (S := S) ν Z (formatLawWin f) (formatMaskWidth A)
    hwidth (fun g hg => format_linear_rate_le g hg)
    (fun mask hmask => format_law_mask_linear H μ L f hf mask hmask)
  have hsub : {x | ¬ ∀ i, ⌊t*d⌋₊ ≤ formatMaskWidth A (Z x) i} ⊆ ⋃ i, Function.eval i ⁻¹' Bad := by
    intro x hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    apply mem_iUnion.mpr ⟨i,?_⟩
    have h : ((∑ j, A.rank (Z x i j) : ℕ) : ℝ) < (⌊t*d⌋₊ : ℝ) := by exact_mod_cast hi
    push_cast at h
    exact h.trans_le (Nat.floor_le (by positivity))
  have hBad : MeasurableSet Bad := measurableSet_lt
    (Finset.measurable_sum _ fun j _ => hX.comp (measurable_pi_apply j)) measurable_const
  have hmean (j : Fin d) : ∫ x, X (x j) ∂W = formatAtlasMean A μ := by
    calc
      _ = ∫ x, X x ∂W.map (Function.eval j) :=
        (integral_map (measurable_pi_apply j).aemeasurable hX.aestronglyMeasurable).symm
      _ = _ := by rw [(measurePreserving_eval (fun _ : Fin d => μ) j).map_eq]; rfl
  have htail := format_dimension_lower_tail W (fun j x => X (x j)) ((m:ℝ)+1)
    (formatAtlasMean A μ) t htm.le (iIndepFun_pi fun _ => hX.aemeasurable)
    (fun j => (hX.comp (measurable_pi_apply j)).aemeasurable)
    (fun j => ae_of_all _ fun x => ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (L.rank_le _)).trans (by linarith)⟩)
    hmean
  calc
    _ ≤ ν.real (⋃ i, Function.eval i ⁻¹' Bad) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hw.trans (measure_mono hsub))
    _ ≤ ∑ i, ν.real (Function.eval i ⁻¹' Bad) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin s, Real.exp (-((formatAtlasMean A μ-t)*d)^2 /
        (2*d*((‖((m:ℝ)+1)‖₊:ℝ)/2)^2)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [(measurePreserving_eval (fun _ : Fin s => W) i).measureReal_preimage hBad.nullMeasurableSet]
      exact htail
    _ = _ := by simp [nsmul_eq_mul,A]

end Network
