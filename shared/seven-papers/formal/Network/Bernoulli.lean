import Network.BernoulliMask
import Network.FormatMaskLower

namespace Network

open Set MeasureTheory

variable {A I : Type} [MeasurableSpace A] {u d b : ℕ} {S : SideInfo u}

noncomputable abbrev formatScalarIID (μ : Measure A) (u d : ℕ) : Measure (Fin u → Fin d → A) :=
  Measure.pi (fun _ : Fin u => Measure.pi (fun _ : Fin d => μ))

def formatScalarMask (atlas : FormatSymbolAtlas A I) (x : Fin u → Fin d → A) :
    Fin u → Fin d → I :=
  fun i k => atlas.tag (x i k)

def formatScalarWin (f : IndexCode S d b A ℝ) : Set (Fin u → Fin d → A) :=
  {x | ∀ i, f.decode i (f.send x,fun j => x j) = x i}

/-- The geometric linearization input used in the existing mask-width bound,
    evaluated at this scalar code's actual success event and tag mask. -/
def FormatScalarMaskLinear (atlas : FormatSymbolAtlas A I) (μ : Measure A)
    (f : IndexCode S d b A ℝ) : Prop :=
  ∀ z : Fin u → Fin d → I,
    formatScalarIID μ u d (formatScalarWin f ∩ formatScalarMask atlas ⁻¹' {z}) ≠ 0 →
    ∃ g : FormatHeterogeneousLinear S (fun i => ∑ k, atlas.rank (z i k)) b,
      FormatHeterogeneousExact g

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]

/-- Exact block success for the actual iid scalar atlas, with the Bernoulli KL exponent. -/
theorem format_scalar_mask_success_kl (atlas : FormatSymbolAtlas A I) (htag : Measurable atlas.tag)
    (hcap : ∀ j, atlas.rank j ≤ 1) (μ : Measure A) [IsProbabilityMeasure μ]
    (f : IndexCode S d b A ℝ) (hdiagram : FormatScalarMaskLinear atlas μ f) {r rate : ℝ}
    (hr : 0 < r) (hrs : r < μ.real (formatScalarRankOne atlas))
    (hs : μ.real (formatScalarRankOne atlas) < 1)
    (hwidth : (b : ℝ) < rate * (⌊r*d⌋₊ : ℕ))
    (hrate : ∀ g : GraphLinearIndexCode S ⌊r*d⌋₊ b, GraphLinearExact g → rate * (⌊r*d⌋₊ : ℕ) ≤ b) :
    (formatScalarIID μ u d).real (formatScalarWin f) ≤
      u * Real.exp (-(d : ℝ) * formatBernoulliKL r (μ.real (formatScalarRankOne atlas))) := by
  let D := Measure.pi (fun _ : Fin d => μ)
  let ν := formatScalarIID μ u d
  let Bad : Set (Fin d → A) := {x | ∑ k, (atlas.rank (atlas.tag (x k)) : ℝ) < r*d}
  let rankBlock (x : Fin d → A) (k : Fin d) : ℝ := atlas.rank (atlas.tag (x k))
  have hblock : Measurable rankBlock := Measurable.of_eval fun k =>
    ((measurable_of_countable (fun j => (atlas.rank j : ℝ))).comp htag).comp (measurable_pi_apply k)
  have hBad : MeasurableSet Bad := measurableSet_lt
    (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).comp hblock)
    measurable_const
  let B : Set (Fin d → ℝ) := {x | ∑ k, x k < r*d}
  have hB : MeasurableSet B := measurableSet_lt
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k) measurable_const
  have htail : D.real Bad ≤ Real.exp (-(d : ℝ) * formatBernoulliKL r (μ.real (formatScalarRankOne atlas))) := by
    change D.real (rankBlock ⁻¹' B) ≤ _
    rw [← map_measureReal_apply hblock hB,format_scalar_mask_block_law atlas htag hcap μ d]
    exact format_bernoulli_lower_tail ⟨μ.real (formatScalarRankOne atlas),by simp⟩ d hr hrs hs
  have hcut := format_mask_width_exclusion ν (formatScalarMask atlas) (formatScalarWin f)
    (fun z i => ∑ k, atlas.rank (z i k)) hwidth hrate hdiagram
  have hsub : {x | ¬ ∀ i : Fin u, ⌊r*d⌋₊ ≤ ∑ k, atlas.rank (formatScalarMask atlas x i k)} ⊆
      ⋃ i : Fin u, Function.eval i ⁻¹' Bad := by
    intro x hx
    change ¬ ∀ i, ⌊r*d⌋₊ ≤ ∑ k, atlas.rank (atlas.tag (x i k)) at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    refine mem_iUnion.mpr ⟨i,?_⟩
    have hc : ((∑ k, atlas.rank (atlas.tag (x i k)) : ℕ) : ℝ) < (⌊r*d⌋₊ : ℝ) := by
      exact_mod_cast hi
    push_cast at hc
    exact hc.trans_le (Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg _)))
  calc
    ν.real (formatScalarWin f) ≤ ν.real (⋃ i, Function.eval i ⁻¹' Bad) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hcut.trans (measure_mono hsub))
    _ ≤ ∑ i, ν.real (Function.eval i ⁻¹' Bad) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin u, Real.exp (-(d : ℝ) * formatBernoulliKL r (μ.real (formatScalarRankOne atlas))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [(measurePreserving_eval (fun _ : Fin u => D) i).measureReal_preimage hBad.nullMeasurableSet]
      exact htail
    _ = _ := by simp [nsmul_eq_mul]

/-- At rank-one mass one every group has the full intrinsic dimension almost surely. -/
theorem format_scalar_mask_success_zero (atlas : FormatSymbolAtlas A I) (htag : Measurable atlas.tag)
    (μ : Measure A) [IsProbabilityMeasure μ] (f : IndexCode S d b A ℝ)
    (hdiagram : FormatScalarMaskLinear atlas μ f) {rate : ℝ}
    (hs : μ.real (formatScalarRankOne atlas) = 1) (hwidth : (b : ℝ) < rate*d)
    (hrate : ∀ g : GraphLinearIndexCode S d b, GraphLinearExact g → rate*d ≤ b) :
    formatScalarIID μ u d (formatScalarWin f) = 0 := by
  let E := formatScalarRankOne atlas
  let D := Measure.pi (fun _ : Fin d => μ)
  let ν := formatScalarIID μ u d
  have hEc : μ Eᶜ = 0 := by
    have h : μ.real Eᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (format_scalar_rank_one_measurable atlas htag),hs,sub_self]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h
  have hcut := format_mask_width_exclusion ν (formatScalarMask atlas) (formatScalarWin f)
    (fun z i => ∑ k, atlas.rank (z i k)) hwidth hrate hdiagram
  have hnull : ν (⋃ i : Fin u, ⋃ k : Fin d, Function.eval i ⁻¹' (Function.eval k ⁻¹' Eᶜ)) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun k =>
      Measure.pi_eval_preimage_null (fun _ : Fin u => D)
        (Measure.pi_eval_preimage_null (fun _ : Fin d => μ) hEc)
  refine le_antisymm (hcut.trans (le_of_eq (measure_mono_null ?_ hnull))) zero_le
  intro x hx
  by_contra hout
  apply hx
  intro i
  have hfull (k : Fin d) : atlas.rank (atlas.tag (x i k)) = 1 := by
    by_contra hm
    exact hout (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,hm⟩⟩)
  simp [formatScalarMask,hfull]

/-- The usual scalar-law form, with the actual non-atomic mass of the Borel source law. -/
theorem format_scalar_exact_success_kl (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : IndexCode S d b ℝ ℝ) (hdiagram : FormatScalarMaskLinear (formatScalarAtlas μ) μ f) {r rate : ℝ}
    (hr : 0 < r) (hrs : r < μ.real (formatScalarAtoms μ)ᶜ) (hs : μ.real (formatScalarAtoms μ)ᶜ < 1)
    (hwidth : (b : ℝ) < rate * (⌊r*d⌋₊ : ℕ))
    (hrate : ∀ g : GraphLinearIndexCode S ⌊r*d⌋₊ b, GraphLinearExact g → rate * (⌊r*d⌋₊ : ℕ) ≤ b) :
    (formatScalarIID μ u d).real (formatScalarWin f) ≤
      u * Real.exp (-(d : ℝ) * formatBernoulliKL r (μ.real (formatScalarAtoms μ)ᶜ)) := by
  simpa only [format_scalar_atlas_rank_one] using
    format_scalar_mask_success_kl (formatScalarAtlas μ) (format_scalar_atlas_measurable μ)
      (format_scalar_atlas_rank_cap μ) μ f hdiagram hr
      (by rwa [format_scalar_atlas_rank_one]) (by rwa [format_scalar_atlas_rank_one]) hwidth hrate

/-- At non-atomic mass one, a width below the full linear bound has zero success probability. -/
theorem format_scalar_exact_success_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : IndexCode S d b ℝ ℝ) (hdiagram : FormatScalarMaskLinear (formatScalarAtlas μ) μ f) {rate : ℝ}
    (hs : μ.real (formatScalarAtoms μ)ᶜ = 1) (hwidth : (b : ℝ) < rate*d)
    (hrate : ∀ g : GraphLinearIndexCode S d b, GraphLinearExact g → rate*d ≤ b) :
    formatScalarIID μ u d (formatScalarWin f) = 0 :=
  format_scalar_mask_success_zero (formatScalarAtlas μ) (format_scalar_atlas_measurable μ)
    μ f hdiagram (by rwa [format_scalar_atlas_rank_one]) hwidth hrate

/-- A fixed rate slack absorbs the integer floor for all sufficiently long blocks. -/
theorem format_scalar_floor_width {ρ r rate : ℝ} (hrate : 0 < rate) (hρ : ρ < rate*r) :
    ∃ N : ℕ, ∀ d b : ℕ, N ≤ d → (b : ℝ) ≤ ρ*d → (b : ℝ) < rate * (⌊r*d⌋₊ : ℕ) := by
  have hgap : 0 < rate*r-ρ := sub_pos.mpr hρ
  obtain ⟨N,hN⟩ := exists_nat_gt (rate / (rate*r-ρ))
  refine ⟨N,?_⟩
  intro d b hd hb
  have hd' : rate / (rate*r-ρ) < (d : ℝ) := hN.trans_le (by exact_mod_cast hd)
  have hslack := (div_lt_iff₀ hgap).mp hd'
  have hround := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (r * (d : ℝ))) hrate
  nlinarith only [hb,hslack,hround]

#print axioms Network.format_scalar_mask_block_law
#print axioms Network.format_scalar_exact_success_kl
#print axioms Network.format_scalar_exact_success_zero

end Network
