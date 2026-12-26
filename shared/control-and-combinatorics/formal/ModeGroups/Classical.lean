import SeparatedCells.Classical
import UniformScatter.Actual
import ClassicalSets.Source
import RateBridge.Asymptotics

namespace Journal.ModeGroups

open Journal.Gaussian Journal.Gaussian.Threshold Journal.ClassicalSets Journal.Concentration
  Journal.UniformScatter Journal.Partition Journal.RateBridge
open Filter MeasureTheory Metric Set
open scoped BigOperators Function Topology

private theorem eventually_light_mass_budget {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ t in cheapLimit, (N : ℝ) * t ^ ξ * observationScale t ^ 2 ≤ δ := by
  have h := (rpow_mul_observationScale_pow_tendsto hξ 2).const_mul (N : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with t ht
  simpa only [← mul_assoc] using ht.le

/-- The retained deterministic source splits into at most a spherical code's worth of
concentrated, physically separated components, up to a uniform weighted omission bound.
The physical centers are the barycenters of the groups before trimming. -/
theorem eventually_retained_mode_groups (d : ℕ) {σ γ : ℝ} (hσ : 1 / 2 < σ) (hγ : 0 < γ) :
    ∃ σ₀ > (0 : ℝ), ∃ μ > (0 : ℝ),
      ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ σ₀ → ∀ δ > (0 : ℝ),
        ∀ᶠ t in cheapLimit, ∀ p : DeterministicPolicy d, NearGain σ γ t p.toNonSignaling →
          let S := retainedSource σ η ε t p
          let R := observationScale t
          let P := rareMassScale σ t
          ∃ n ≤ sphericalCodeNumber d (signalRadius σ),
            ∃ z : Fin n → Signal d, ∃ C : Fin n → Set (Signal d),
              (∀ i, MeasurableSet (C i) ∧ C i ⊆ S) ∧ Pairwise (Disjoint on C) ∧
              (∀ i, ∀ x ∈ C i, dist (p.sender x) (z i) ≤ t ^ (1 / 8 : ℝ)) ∧
              (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, μ * R ≤ dist (p.sender x) (p.sender y)) ∧
              (sourceLaw d σ).real (S \ ⋃ i, C i) * R ^ 2 ≤ δ * P := by
  obtain ⟨Δ, hΔ, hpartition⟩ := Journal.SeparatedCells.eventually_partition_good_near d hσ hγ
  let ε' := min Δ (1 / 8)
  have hε' : 0 < ε' := lt_min hΔ (by norm_num)
  have hε'Δ : ε' ≤ Δ := min_le_left _ _
  have hε'₁ : ε' ≤ 1 / 8 := min_le_right _ _
  let ρ := ε' / 4
  let ξ := ε' / 16
  let μ := ε' / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hμ : 0 < μ := half_pos hε'
  have h2ρ : 2 * ρ < ε' := by dsimp only [ρ]; linarith only [hε']
  have hgap : (1 - ε' / 2 + ρ) ^ 2 + ξ + ξ < 1 := by
    dsimp only [ρ, ξ]
    nlinarith only [hε', mul_nonneg hε'.le (sub_nonneg.mpr hε'₁)]
  have hscatterGap : (ε' + ρ) ^ 2 + 2 * (1 / 8 : ℝ) < 1 := by
    have hsmall : ε' + ρ ≤ 1 / 4 := by dsimp only [ρ]; linarith only [hε'₁]
    have hsq := pow_le_pow_left₀ (add_nonneg hε'.le hρ.le) hsmall 2
    linarith only [hsq]
  obtain ⟨N, hpart⟩ := hpartition ε' hε' hε'Δ ρ ξ ξ hρ h2ρ hξ hgap
  refine ⟨ε' / 3, by positivity, μ, hμ, fun η _ ε _ hε δ hδ => ?_⟩
  let M := sphericalCodeNumber d (signalRadius σ)
  let κ := δ / (2 * ((M : ℝ) + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hscatter := near_farSource_mass_eventually_le d hσ hγ hscatterGap hκ 2
  have hlight := eventually_light_mass_budget hξ (half_pos hδ) N
  filter_upwards [hpart, hscatter, hlight, observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))]
    with t hpart hscatter hlight hR
  intro p hp
  let S := retainedSource σ η ε t p
  let R := observationScale t
  let P := rareMassScale σ t
  let ν := sourceLaw d σ
  have hP : 0 < P := sourceMass_pos σ hR
  have hS : MeasurableSet S := retainedSource_measurable σ η ε t p
  have hclip (x : Signal d) (hx : x ∈ S) : R / 4 < ‖p.sender x - affineSlope σ t • x‖ :=
    (retained_source_discarded_pos hx).1
  have hloc (x : Signal d) (hx : x ∈ S) : R⁻¹ • p.sender x ∈ annulus d (signalRadius σ) Δ := by
    have hg := retained_source_scaled_geometry hR hx
    have hεΔ : 3 * ε ≤ Δ := by linarith only [hε, hε'Δ]
    have hε₂ : 2 * ε ≤ Δ := by linarith only [hε, hε'Δ, hε'.le]
    change |‖R⁻¹ • p.sender x‖ - signalRadius σ| ≤ Δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
    exact abs_le.mpr ⟨by linarith only [hεΔ, hg.2.2.1], by linarith only [hε₂, hg.2.2.2.1]⟩
  obtain ⟨n, hn, c, A, hAm, hAdis, _, hAnear, hAsep, hAsub, hAlight⟩ := hpart p S hp hS hloc hclip
  have hsub (i : Fin n) : A i ⊆ S := (subset_iUnion A i).trans hAsub
  let F (i : Fin n) := farSource σ p (A i) (t ^ (1 / 8 : ℝ))
  let C (i : Fin n) := A i \ F i
  let z (i : Fin n) := mean (signalMeasure σ p (A i))
  have hFi (i : Fin n) : ν.real (F i) ≤ κ * P / R ^ 2 :=
    hscatter p (A i) (R • c i) hp (hAm i).1
      (fun x hx => hclip x (hsub i hx)) (fun x hx => mem_closedBall.mpr (hAnear i x hx))
  have hremain : ∀ i, MeasurableSet (C i) ∧ C i ⊆ S := fun i =>
    ⟨(hAm i).1.diff (farSource_measurable (hAm i).1 _), sdiff_subset.trans (hsub i)⟩
  refine ⟨n, hn, z, C, hremain, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hAdis hij).mono (sdiff_subset : C i ⊆ A i) (sdiff_subset : C j ⊆ A j)
  · intro i x hx
    rw [dist_eq_norm]
    exact retained_dist_le hx
  · intro i j hij x hx y hy
    have hμeq : μ = ε' - 2 * ρ := by dsimp [μ, ρ]; ring
    rw [hμeq]
    exact hAsep i j hij x hx.1 y hy.1
  have hloss : S \ (⋃ i, C i) ⊆ (S \ (⋃ i, A i)) ∪ (⋃ i, F i) := by
    intro x hx
    by_cases hA : x ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hA
      exact Or.inr (mem_iUnion.mpr ⟨i, by
        by_contra hf
        exact hx.2 (mem_iUnion.mpr ⟨i, hi, hf⟩)⟩)
    · exact Or.inl ⟨hx.1, hA⟩
  have hAloss : ν.real (S \ ⋃ i, A i) * R ^ 2 ≤ (δ / 2) * P := by
    calc
      _ ≤ ((N : ℝ) * (P * t ^ ξ)) * R ^ 2 := mul_le_mul_of_nonneg_right hAlight (sq_nonneg _)
      _ = ((N : ℝ) * t ^ ξ * R ^ 2) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlight hP.le
  have hFloss : ν.real (⋃ i, F i) * R ^ 2 ≤ (δ / 2) * P := by
    have hcount : (n : ℝ) ≤ (M : ℝ) + 1 := (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
    calc
      _ ≤ (∑ i, ν.real (F i)) * R ^ 2 := mul_le_mul_of_nonneg_right (measureReal_iUnion_fintype_le F) (sq_nonneg _)
      _ ≤ (∑ _i : Fin n, κ * P / R ^ 2) * R ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hFi i) (sq_nonneg _)
      _ = (n : ℝ) * (κ * P) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
          div_mul_cancel₀ _ (sq_pos_of_pos hR).ne']
      _ ≤ ((M : ℝ) + 1) * (κ * P) := mul_le_mul_of_nonneg_right hcount (mul_nonneg hκ.le hP.le)
      _ = _ := by
        unfold κ
        field_simp [show (0 : ℝ) < (M : ℝ) + 1 by positivity]
  have hmass : ν.real (S \ ⋃ i, C i) ≤ ν.real (S \ ⋃ i, A i) + ν.real (⋃ i, F i) :=
    (measureReal_mono hloss (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  calc
    _ ≤ (ν.real (S \ ⋃ i, A i) + ν.real (⋃ i, F i)) * R ^ 2 := mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
    _ = ν.real (S \ ⋃ i, A i) * R ^ 2 + ν.real (⋃ i, F i) * R ^ 2 := add_mul _ _ _
    _ ≤ (δ / 2) * P + (δ / 2) * P := add_le_add hAloss hFloss
    _ = _ := by ring

end Journal.ModeGroups

#print axioms Journal.ModeGroups.eventually_retained_mode_groups
