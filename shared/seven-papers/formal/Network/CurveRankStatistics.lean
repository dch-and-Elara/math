import Network.CurveRankRates

namespace Network

open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section

/-- The layer distribution and both intrinsic statistics for a law
concentrated at a single chart rank. -/
structure CurveRankStatistics {m : ℕ} {D : FormatDefinability} {T : FormatLawChartTheory m D}
    {μ : Measure (Block m)} [IsProbabilityMeasure μ] (A : FormatLayeredAtlas D T μ) (k : ℕ) : Prop where
  rank_ae : ∀ᵐ x ∂μ, A.atlas.rank (A.atlas.tag x) = k
  layer_mass : ∀ r, μ (A.layer r) = if k ≤ r then 1 else 0
  stratum_mass : ∀ r, μ (formatLawStratum A r) = if r = k then 1 else 0
  average : formatAtlasMean A.atlas μ = (k : ℝ)
  top : formatLawTop A = k

variable {m : ℕ} {D : FormatDefinability} {T : FormatLawChartTheory m D} {μ : Measure (Block m)}
  [IsProbabilityMeasure μ]

theorem curve_rank_statistics_of_ae (A : FormatLayeredAtlas D T μ) {k : ℕ}
    (h : ∀ᵐ x ∂μ, A.atlas.rank (A.atlas.tag x) = k) : CurveRankStatistics A k := by
  have hl (r : ℕ) : A.layer r =ᵐ[μ] {x : Block m | k ≤ r} := by
    filter_upwards [h,A.rank_layer] with x hx hL
    exact (hL r).symm.trans (by rw [hx])
  have hs (r : ℕ) : {x : Block m | A.atlas.rank (A.atlas.tag x) = r} =ᵐ[μ] {x : Block m | r = k} := by
    filter_upwards [h] with x hx
    simp [hx,eq_comm]
  have hmass (r : ℕ) : μ (formatLawStratum A r) = if r = k then 1 else 0 := by
    rw [← measure_congr (format_law_stratum_ae A r), measure_congr (hs r)]
    split <;> simp_all
  refine ⟨h,fun r => ?_,hmass,?_,?_⟩
  · rw [measure_congr (hl r)]
    by_cases hr : k ≤ r <;> simp [hr]
  · unfold formatAtlasMean
    rw [integral_congr_ae (h.mono fun _ hx => congrArg (fun n : ℕ => (n : ℝ)) hx)]
    simp
  · have hp := (format_law_top_stratum A).1
    change μ (formatLawStratum A (formatLawTop A)) ≠ 0 at hp
    by_contra hn
    exact hp (by simp [hmass, hn])

private theorem rank_ae_of_mean_top (A : FormatLayeredAtlas D T μ) {k : ℕ}
    (hMean : formatAtlasMean A.atlas μ = (k : ℝ)) (hTop : formatLawTop A = k) :
    ∀ᵐ x ∂μ, A.atlas.rank (A.atlas.tag x) = k := by
  let f (x : Block m) : ℝ := A.atlas.rank (A.atlas.tag x)
  have hmeas : Measurable f :=
    (measurable_of_countable (fun i : ℕ × ℕ => (A.atlas.rank i : ℝ))).comp A.tag_measurable
  have hi : Integrable f μ := (integrable_const (m : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (A.rank_le (A.atlas.tag x)))
  have hle : f ≤ᵐ[μ] fun _ => (k : ℝ) :=
    (format_law_top_ae A).mono fun _ hx => Nat.cast_le.mpr (hTop ▸ hx)
  have he : ∫ x, f x ∂μ = ∫ _ : Block m, (k : ℝ) ∂μ := by
    simpa [f, formatAtlasMean] using hMean
  exact ((integral_eq_iff_of_ae_le hi (integrable_const _) hle).mp he).mono fun x hx =>
    Nat.cast_inj.mp (show (A.atlas.rank (A.atlas.tag x) : ℝ) = k from hx)

private theorem rank_statistics_of_link {m k : ℕ} (a : Fin m → ℝ) (L : CurveOminimal)
    {T : FormatLawChartTheory (m+1) L.code} (H : FormatLawRateGeometry L.code T)
    (A : FormatLayeredAtlas L.code T (curveLaw a))
    (hb : CurveRateRegion (fun _ : Fin 1 => ∅) .blockSuccess a L = Ici (k : ℝ))
    (he : CurveRateRegion (fun _ : Fin 1 => ∅) .aeExact a L = Ici (k : ℝ)) :
    CurveRankStatistics A k := by
  let S : SideInfo 1 := fun _ => ∅
  have hrate : formatLinearRate S = 1 := (curve_rank_linearRate_eq S).trans curve_single_link_linear
  obtain ⟨hB,hE⟩ := format_law_closed_rates (S := S) H A
  rw [hrate, mul_one] at hB hE
  rw [curve_rank_region_eq S L a .blockSuccess] at hb
  rw [curve_rank_region_eq S L a .aeExact] at he
  have hmean := Set.Ici_injective (hB.symm.trans hb)
  have htop : (formatLawTop A : ℝ) = k := Set.Ici_injective (hE.symm.trans he)
  exact curve_rank_statistics_of_ae A (rank_ae_of_mean_top A hmean (Nat.cast_inj.mp htop))

theorem curve_rank_semialgebraic {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (L : CurveSemialgebraic) {T : FormatLawChartTheory (m+1) L.geom.code}
    (H : FormatLawRateGeometry L.geom.code T) (A : FormatLayeredAtlas L.geom.code T (curveLaw a)) :
    CurveRankStatistics A (m+1) := by
  apply rank_statistics_of_link a L.geom H A
  · rw [curve_semialgebraic_region _ L .blockSuccess a ha, curve_single_link_linear, mul_one]
  · rw [curve_semialgebraic_region _ L .aeExact a ha, curve_single_link_linear, mul_one]

theorem curve_rank_restricted_analytic {m : ℕ} (a : Fin m → ℝ) (L : CurveRestrictedAnalytic)
    {T : FormatLawChartTheory (m+1) L.geom.code} (H : FormatLawRateGeometry L.geom.code T)
    (A : FormatLayeredAtlas L.geom.code T (curveLaw a)) : CurveRankStatistics A 1 := by
  apply rank_statistics_of_link a L.geom H A
  · rw [curve_restricted_analytic_region _ L .blockSuccess a, curve_single_link_linear, Nat.cast_one]
  · rw [curve_restricted_analytic_region _ L .aeExact a, curve_single_link_linear, Nat.cast_one]

/-- Build the maximal-layer atlases for the same probability law in both
languages and compute the two distributions of their ranks. -/
theorem curve_rank_same_law {m : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    (P : CurveSemialgebraic) (Q : CurveRestrictedAnalytic)
    {T : FormatLawChartTheory (m+1) P.geom.code} {U : FormatLawChartTheory (m+1) Q.geom.code}
    (HP : FormatLawRateGeometry P.geom.code T) (HQ : FormatLawRateGeometry Q.geom.code U) :
    ∃ (A : FormatLayeredAtlas P.geom.code T (curveLaw a))
      (B : FormatLayeredAtlas Q.geom.code U (curveLaw a)),
      CurveRankStatistics A (m+1) ∧ CurveRankStatistics B 1 := by
  obtain ⟨A⟩ := format_maximal_layers_to_atlas P.geom.code T (curveLaw a)
  obtain ⟨B⟩ := format_maximal_layers_to_atlas Q.geom.code U (curveLaw a)
  exact ⟨A,B,curve_rank_semialgebraic a ha P HP A,curve_rank_restricted_analytic a Q HQ B⟩

end
#print axioms curve_rank_semialgebraic
#print axioms curve_rank_restricted_analytic
#print axioms curve_rank_same_law
end Network
