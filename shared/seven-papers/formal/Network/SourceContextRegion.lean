import Network.SourceContextCrop

namespace Network.Source
open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology

variable {s n : ℕ} (G : Topology s n) {μ ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Independent scalar contexts may have distinct conditional laws. The common
    scale is fixed before choosing the block. The resulting diagrams retain the
    wire widths and local gains, and the source-rate vector converges unchanged. -/
theorem context_zoom_region {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]
    {ρ : ∀ j, Measure (Z j)} [∀ j, IsProbabilityMeasure (ρ j)]
    {r ε : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 ≤ ε j)
    (hεt : Tendsto ε atTop (𝓝 0)) (C : ∀ j, ContextZoom (ρ j) ν μ (r j) (ε j))
    (hbad : Tendsto (fun j => ρ j (C j).goodᶜ) atTop (𝓝 0)) :
    RobustRegion G μ ⊆ RobustRegion G ν := by
  apply closure_mono
  rintro z ⟨d,b,N,L,f,hN,hNt,hL,hE,hRate⟩
  let a (j : ℕ) := ENNReal.ofReal (1/((j:ℝ)+1))
  have hap (j : ℕ) : 0 < a j := ENNReal.ofReal_pos.mpr (by positivity)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  let err (j : ℕ) := ρ j (C j).goodᶜ + a j
  have herr : Tendsto err atTop (𝓝 0) := by simpa only [zero_add] using hbad.add ha
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (herr.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1/2)))
  let q (j : ℕ) := j+j₀
  have hq : Tendsto q atTop atTop := tendsto_add_atTop_nat _
  have hchoose (j : ℕ) : ∃ k ≥ j, ENNReal.ofReal ((r (q j))⁻¹^2)*normalizedMSE G μ (f k) < a (q j) := by
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((r (q j))⁻¹^2)) hE
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hh
    exact ((eventually_ge_atTop j).and (hh.eventually (gt_mem_nhds (hap _)))).exists
  choose k hk hkE using hchoose
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  choose D F hFL hD hFE using fun j => context_crop_finite (C (q j)) (hr (q j)) (hε (q j)) (hL (k j))
    (hj₀ (q j) (Nat.le_add_left _ _)) (add_le_add le_rfl (hkE j).le)
  refine ⟨D,b ∘ k,N ∘ k,L,F,fun j => hN (k j),hNt.comp hkt,hFL,?_,?_⟩
  · have hδ : Tendsto (fun j => ENNReal.ofReal ((errorGain G L*ε (q j))^2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hεt.comp hq).const_mul (errorGain G L)).pow 2)
    have hm := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)*Fintype.card (DemandGate G)) hδ (Or.inr (by finiteness))
    have he := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) (herr.comp hq) (Or.inr (by norm_num))
    simp only [mul_zero] at hm he
    have H := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) (he.add hm) (Or.inr (by norm_num))
    simp only [add_zero,mul_zero] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) hFE
  · have hgo := tendsto_pi_nhds.mp hRate.fst_nhds
    have htotal : Tendsto (fun j => (↑(∑ i, d (k j) i : ℕ) : ℝ)/N (k j)) atTop (𝓝 (∑ i, z.1 i)) := by
      simpa only [normalized,Function.comp_def,Nat.cast_sum,Finset.sum_div] using
        tendsto_finsetSum Finset.univ (fun i _ => (hgo i).comp hkt)
    have hreal : Tendsto (fun j => (err (q j)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (herr.comp hq)
    apply Tendsto.prodMk_nhds _ (hRate.snd_nhds.comp hkt)
    apply tendsto_pi_nhds.mpr
    intro i
    have hlo : Tendsto (fun j => (d (k j) i:ℝ)/N (k j) -
        (err (q j)).toReal*((↑(∑ i, d (k j) i : ℕ):ℝ)/N (k j))) atTop (𝓝 (z.1 i)) := by
      simpa only [normalized,Function.comp_def,zero_mul,sub_zero] using
        ((hgo i).comp hkt).sub (hreal.mul htotal)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo ((hgo i).comp hkt) ?_ ?_
    · intro j
      have hne : err (q j) ≠ ∞ := ne_top_of_lt (hj₀ (q j) (Nat.le_add_left _ _))
      have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hne (by finiteness)) (hD j i).2
      rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Nat.cast_sub (hD j i).1] at hh
      change (d (k j) i:ℝ)/N (k j) - (err (q j)).toReal*((↑(∑ i, d (k j) i : ℕ):ℝ)/N (k j)) ≤
        (D j i:ℝ)/N (k j)
      rw [← mul_div_assoc,← sub_div,div_le_div_iff_of_pos_right (hN _)]
      linarith
    · exact fun j => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hD j i).1) (hN _).le

#print axioms Network.Source.context_zoom_region
end Network.Source
