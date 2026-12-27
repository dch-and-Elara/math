import Width.ShiftLimit
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter Set MeasureTheory
open scoped Classical ENNReal Topology BigOperators BoundedContinuousFunction

namespace Width.Marked

/-- Keep the closed-event mass at the same weak cluster point used to obtain
    stationarity and almost-sure exactness. -/
theorem stationary_exact_closed_of_approx {P N : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [HasOuterApproxClosed P]
    (μ : N → ProbabilityMeasure P) (l : Filter N) [NeBot l]
    (hcompact : IsCompact (closure (range μ)))
    (shift : ℤ → P → P) (hshift : ∀ t, Continuous (shift t))
    (g : P →ᵇ ℝ) (hg : ∀ p, 0 ≤ g p)
    (hboundary : ∀ (t : ℤ) (f : P →ᵇ ℝ),
      Tendsto (fun j => (∫ p, f (shift t p) ∂(μ j : Measure P)) -
        ∫ p, f p ∂(μ j : Measure P)) l (𝓝 0))
    (hloss : Tendsto (fun j => ∫ p, g p ∂(μ j : Measure P)) l (𝓝 0))
    {F : Set P} (hF : IsClosed F) {c : ℝ≥0∞}
    (hmass : ∀ᶠ j in l, c ≤ (μ j : Measure P) F) :
    ∃ ν : ProbabilityMeasure P, (∀ t, MeasurePreserving (shift t) ν ν) ∧
      (∀ᵐ p ∂(ν : Measure P), ∀ t : ℤ, g (shift t p) = 0) ∧
      c ≤ (ν : Measure P) F := by
  have hmap : Filter.map μ l ≤ 𝓟 (closure (range μ)) :=
    le_principal_iff.mpr (eventually_map.mpr
      (Eventually.of_forall (fun j => subset_closure (mem_range_self j))))
  obtain ⟨ν, _, hν⟩ := hcompact.exists_mapClusterPt hmap
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU
  have hpreserves (t : ℤ) : MeasurePreserving (shift t) ν ν := by
    have hmeas (j : N) : AEMeasurable (shift t) (μ j : Measure P) :=
      (hshift t).measurable.aemeasurable
    let mapped := fun j => (μ j).map (shift t)
    have htest : Tendsto mapped (U : Filter N) (𝓝 ν) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      have h := ((hboundary t f).mono_left hUl).add (hlim f)
      simp only [sub_add_cancel, zero_add] at h
      simpa [mapped, ProbabilityMeasure.toMeasure_map, integral_map (hmeas _)
        f.continuous.measurable.aestronglyMeasurable] using h
    have hlimit := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hU (hshift t)
    have he := tendsto_nhds_unique hlimit htest
    exact ⟨(hshift t).measurable,
      by simpa [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure he⟩
  have hzeroIntegral : ∫ p, g p ∂(ν : Measure P) = 0 :=
    tendsto_nhds_unique (hlim g) (hloss.mono_left hUl)
  have hzero := (integral_eq_zero_iff_of_nonneg hg (g.integrable (ν : Measure P))).mp hzeroIntegral
  have haezero : ∀ᵐ p ∂(ν : Measure P), ∀ t : ℤ, g (shift t p) = 0 := by
    apply ae_all_iff.mpr
    intro t
    apply (ae_map_iff (hpreserves t).measurable.aemeasurable
      (measurableSet_eq_fun g.continuous.measurable measurable_const)).mp
    rw [(hpreserves t).map_eq]
    exact hzero
  have hle : c ≤ (U : Filter N).limsup (fun j => (μ j : Measure P) F) :=
    le_limsup_of_frequently_le (hmass.filter_mono hUl).frequently
  exact ⟨ν, hpreserves, haezero, hle.trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hU hF)⟩

abbrev Path (L X : Type) := ℤ → L × X

/-- The positive-mass closed-event weak limit used in 3163 §2. The empirical
    measures count repeated shifts with multiplicity and use prefixes of length
    `n+1`. The limit is invariant under every integer shift. -/
theorem stationary_exact_positive_closed_limit {L X : Type}
    [Countable L] [TopologicalSpace L] [DiscreteTopology L]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace (Path L X)] [BorelSpace (Path L X)] [HasOuterApproxClosed (Path L X)]
    (z : Path L X) (F : Set (Path L X)) (hF : IsClosed F)
    (g : Path L X →ᵇ ℝ) (hg : ∀ p, 0 ≤ g p)
    (hloss : Tendsto (fun j : ℕ => g (shiftPath (j : ℤ) z)) atTop (𝓝 0))
    (hFfreq : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (↑(n+1) : ℝ≥0∞)⁻¹ *
        ↑(((Finset.range (n+1)).filter (fun j : ℕ => shiftPath (j : ℤ) z ∈ F)).card))
    (htight : ∀ t : ℤ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set L, K.Finite ∧ ∀ n : ℕ,
      (↑(n+1) : ℝ≥0∞)⁻¹ *
        ↑(((Finset.range (n+1)).filter (fun j : ℕ => (z (t+(j : ℤ))).1 ∉ K)).card) ≤ ε) :
    ∃ μ : ProbabilityMeasure (Path L X),
      (∀ t : ℤ, MeasurePreserving (shiftPath t) (μ : Measure (Path L X)) (μ : Measure (Path L X))) ∧
      (∀ᵐ p ∂(μ : Measure (Path L X)), ∀ t : ℤ, g (shiftPath t p) = 0) ∧
      (μ : Measure (Path L X)) F ≠ 0 := by
  let k (n : ℕ) := n+1
  have hk (n : ℕ) : 0 < k n := Nat.succ_pos n
  have hkInf : Tendsto k atTop atTop := tendsto_add_atTop_nat 1
  let μ (n : ℕ) := empirical (k n) (hk n) (fun j => shiftPath (j : ℤ) z)
  have hcompact : IsCompact (closure (range μ)) := by
    apply compact_closure_of_coordinate_cutoffs
    intro t ε hε
    obtain ⟨K, hK, htail⟩ := htight t ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n,rfl⟩
    have hE : MeasurableSet {p : Path L X | (p t).1 ∉ K} :=
      ((isOpen_discrete Kᶜ).preimage (continuous_fst.comp (continuous_apply t))).measurableSet
    rw [show (μ n : Measure (Path L X)) {p | (p t).1 ∉ K} =
      (↑(n+1) : ℝ≥0∞)⁻¹ *
        ↑(((Finset.range (n+1)).filter (fun j : ℕ => (z (t+(j : ℤ))).1 ∉ K)).card) from
        empirical_apply (k n) (hk n) (fun j => shiftPath (j : ℤ) z) _ hE]
    exact htail n
  have hboundary (t : ℤ) (f : Path L X →ᵇ ℝ) :
      Tendsto (fun n => (∫ p, f (shiftPath t p) ∂(μ n : Measure (Path L X))) -
        ∫ p, f p ∂(μ n : Measure (Path L X))) atTop (𝓝 0) := by
    have hzero (p : Path L X) : shiftPath 0 p = p := by
      funext i
      simp [shiftPath]
    simpa only [shiftAverage, μ, hzero] using
      shiftAverage_differences_vanish k hk hkInf (fun _ => z) f t
  have hmean : Tendsto (fun n => ∫ p, g p ∂(μ n : Measure (Path L X))) atTop (𝓝 0) := by
    simpa only [μ, empirical_integral, Function.comp_def] using hloss.cesaro.comp hkInf
  obtain ⟨c, hc, hcfreq⟩ := hFfreq
  have hmass : ∀ᶠ n in atTop, c ≤ (μ n : Measure (Path L X)) F := by
    filter_upwards [hcfreq] with n hn
    simpa only [μ, k, empirical_apply _ _ _ F hF.measurableSet] using hn
  obtain ⟨ν, hν, hzero, hpositive⟩ :=
    stationary_exact_closed_of_approx μ atTop hcompact shiftPath continuous_shiftPath g hg
      hboundary hmean hF hmass
  exact ⟨ν, hν, hzero, (hc.trans_le hpositive).ne'⟩

#print axioms Width.Marked.stationary_exact_positive_closed_limit

end Width.Marked
