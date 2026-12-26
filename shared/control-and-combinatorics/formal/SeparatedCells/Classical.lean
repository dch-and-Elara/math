import Partition.Cells
import Gaussian.PhysicalClusters
import ClusterTest.Converse
import Gaussian.PhysicalMass
import Gaussian.LocalBudget

namespace Journal.SeparatedCells

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Comparison Journal.Localization
  Journal.ClusterTest Journal.Partition
open Filter MeasureTheory Set
open scoped Function ENNReal Topology

variable {d : ℕ}

private theorem scaled_dist {R : ℝ} (hR : 0 < R) (x y : Signal d) :
    dist (R • x) (R • y) = dist x y * R := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, dist_eq_norm, mul_comm]

/-- Finite grouping of the heavy source cells, retaining separation between the actual
    sender outputs of different groups. -/
theorem eventually_partition_good (d : ℕ) {σ : ℝ} (hs : 1 / 2 < σ) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ δ →
      ∀ ρ ξ η K : ℝ, 0 < ρ → 2 * ρ < ε → 0 < K → (1 - ε / 2 + ρ) ^ 2 + ξ + η < 1 →
      ∃ N : ℕ, ∀ᶠ t in cheapLimit,
        ∀ (p : DeterministicPolicy d) (G : Set (Signal d)) (α h : ℝ),
          MeasurableSet G →
          (∀ y ∈ G, (observationScale t)⁻¹ • p.sender y ∈ annulus d (signalRadius σ) δ) →
          (∀ y ∈ G, h < ‖p.sender y - α • y‖) →
          (let q := (senderLaw σ p.toNonSignaling).real (Localization.discarded α h)
           q ≤ rareMassScale σ t * t ^ (-η) ∧
             discardedTracking σ α h p.toNonSignaling ≤
               ENNReal.ofReal (K * t * q * observationScale t ^ 2)) →
          ∃ n ≤ sphericalCodeNumber d (signalRadius σ),
            ∃ z : Fin n → Signal d, ∃ C : Fin n → Set (Signal d),
              (∀ j, MeasurableSet (C j) ∧
                ENNReal.ofReal (rareMassScale σ t * t ^ ξ) ≤ sourceLaw d σ (C j)) ∧
              Pairwise (Disjoint on C) ∧
              (∀ j, z j ∈ annulus d (signalRadius σ) δ) ∧
              (∀ j, ∀ y ∈ C j, dist (p.sender y) (observationScale t • z j) ≤
                (ε + ρ) * observationScale t) ∧
              (∀ j k, j ≠ k → ∀ x ∈ C j, ∀ y ∈ C k,
                (ε - 2 * ρ) * observationScale t ≤ dist (p.sender x) (p.sender y)) ∧
              (⋃ j, C j) ⊆ G ∧
              (sourceLaw d σ).real (G \ ⋃ j, C j) ≤ (N : ℝ) * (rareMassScale σ t * t ^ ξ) := by
  classical
  obtain ⟨δ, hδ, hcluster⟩ := eventually_classical_clusters d hs
  refine ⟨δ, hδ, fun ε hε hεδ ρ ξ η K hρ h2ρ hK hgap => ?_⟩
  obtain ⟨N, c, hc, hpart⟩ := finite_annular_partition (X := Signal d) d (signalRadius σ) δ hρ
  refine ⟨N, ?_⟩
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp _ => hp⟩
  filter_upwards [hcluster ε hε hεδ ρ ξ η K h2ρ hK hgap,
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)), ht0] with t hgroups hR ht
  intro p G α h hG hloc hclip hcoarse
  let R := observationScale t
  let μ := sourceLaw d σ
  let q := (senderLaw σ p.toNonSignaling).real (Localization.discarded α h)
  let T := rareMassScale σ t * t ^ ξ
  let f : Signal d → Signal d := fun y => R⁻¹ • p.sender y
  have hf : Measurable f := by
    unfold f
    exact p.sender_measurable.const_smul (R⁻¹)
  have hunscale (y : Signal d) : R • f y = p.sender y := by
    rw [show f y = R⁻¹ • p.sender y from rfl, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hT : 0 ≤ T := mul_nonneg (sourceMass_pos σ hR).le (Real.rpow_nonneg ht.le _)
  obtain ⟨A, hA, hdis, hcover, hdist⟩ := hpart f G hf hG hloc
  let I := {i : Fin N // ENNReal.ofReal T ≤ μ (A i)}
  have hsub (i : Fin N) : A i ⊆ G := by
    rw [← hcover]
    exact Set.subset_iUnion A i
  have hphysical (i : Fin N) (y : Signal d) (hy : y ∈ A i) :
      dist (p.sender y) (R • c i) ≤ ρ * R := by
    rw [← hunscale y, scaled_dist hR]
    exact mul_le_mul_of_nonneg_right (hdist i y hy).le hR.le
  have htrack (i j : I) : trackingOn σ p (A i.1 ∪ A j.1) ≤ ENNReal.ofReal (K * t * q * R ^ 2) :=
    (trackingOn_le_discardedTracking σ α h p ((hA i.1).union (hA j.1))
      (fun y hy => hclip y (Set.union_subset (hsub i.1) (hsub j.1) hy))).trans hcoarse.2
  obtain ⟨n, hn, label, hsurj, hlabel⟩ :=
    hgroups (I := I) p (fun i => A i.1) (fun i => c i.1) q measureReal_nonneg hcoarse.1
      (fun i => hA i.1) (fun i => i.2) (fun i => hc i.1) (fun i => hphysical i.1) htrack
  choose rep hrep using hsurj
  let z (j : Fin n) := c (rep j).1
  let C (j : Fin n) : Set (Signal d) := ⋃ i : {i : I // label i = j}, A i.1.1
  have hCcover : (⋃ j, C j) = ⋃ i : I, A i.1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hj
      exact Set.mem_iUnion.mpr ⟨i.1, hi⟩
    · intro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨label i, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hi⟩⟩
  have hCsub (j : Fin n) : A (rep j).1 ⊆ C j :=
    fun _ hy => Set.mem_iUnion.mpr ⟨⟨rep j, hrep j⟩, hy⟩
  refine ⟨n, hn, z, C, ?_, ?_, fun j => hc (rep j).1, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨MeasurableSet.iUnion fun i => hA i.1.1, (rep j).2.trans (measure_mono (hCsub j))⟩
  · intro j k hjk
    change Disjoint (C j) (C k)
    rw [Set.disjoint_left]
    intro y hy hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hz
    have hne : i.1.1 ≠ l.1.1 := fun e =>
      hjk (i.2.symm.trans ((congrArg label (Subtype.ext e)).trans l.2))
    exact Set.disjoint_left.mp (hdis hne) hi hl
  · intro j y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    have hnear := (hlabel i.1 (rep j)).mp (i.2.trans (hrep j).symm)
    calc
      _ ≤ dist (p.sender y) (R • c i.1.1) + dist (R • c i.1.1) (R • z j) := dist_triangle _ _ _
      _ ≤ ρ * R + ε * R := by
        rw [scaled_dist hR]
        exact add_le_add (hphysical i.1.1 y hi) (mul_le_mul_of_nonneg_right hnear.le hR.le)
      _ = _ := by ring
  · intro j k hjk x hx y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hy
    have hfar : ε ≤ dist (c i.1.1) (c l.1.1) :=
      le_of_not_gt fun hlt => hjk (i.2.symm.trans (((hlabel i.1 l.1).mpr hlt).trans l.2))
    have hcentres : ε * R ≤ dist (R • c i.1.1) (R • c l.1.1) := by
      rw [scaled_dist hR]
      exact mul_le_mul_of_nonneg_right hfar hR.le
    have htri₁ := dist_triangle (R • c i.1.1) (p.sender x) (R • c l.1.1)
    have htri₂ := dist_triangle (p.sender x) (p.sender y) (R • c l.1.1)
    rw [dist_comm (R • c i.1.1) (p.sender x)] at htri₁
    change (ε - 2 * ρ) * R ≤ dist (p.sender x) (p.sender y)
    nlinarith only [hcentres, htri₁, htri₂, hphysical i.1.1 x hi, hphysical l.1.1 y hl]
  · rw [hCcover]
    exact iUnion_subset fun i => hsub i.1
  · rw [hCcover]
    exact light_cells_mass_le μ A (le_of_eq hcover.symm) hT

/-- At the paper's affine slope and displacement cutoff, near gain supplies both
    the physical mass upper bound and the discarded tracking budget. -/
theorem eventually_partition_good_near (d : ℕ) {σ γ : ℝ} (hs : 1 / 2 < σ) (hγ : 0 < γ) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ δ →
      ∀ ρ ξ η : ℝ, 0 < ρ → 2 * ρ < ε → 0 < η → (1 - ε / 2 + ρ) ^ 2 + ξ + η < 1 →
      ∃ N : ℕ, ∀ᶠ t in cheapLimit,
        ∀ (p : DeterministicPolicy d) (G : Set (Signal d)),
          NearGain σ γ t p.toNonSignaling → MeasurableSet G →
          (∀ y ∈ G, (observationScale t)⁻¹ • p.sender y ∈ annulus d (signalRadius σ) δ) →
          (∀ y ∈ G, observationScale t / 4 < ‖p.sender y - affineSlope σ t • y‖) →
          ∃ n ≤ sphericalCodeNumber d (signalRadius σ),
            ∃ z : Fin n → Signal d, ∃ C : Fin n → Set (Signal d),
              (∀ j, MeasurableSet (C j) ∧
                ENNReal.ofReal (rareMassScale σ t * t ^ ξ) ≤ sourceLaw d σ (C j)) ∧
              Pairwise (Disjoint on C) ∧
              (∀ j, z j ∈ annulus d (signalRadius σ) δ) ∧
              (∀ j, ∀ y ∈ C j, dist (p.sender y) (observationScale t • z j) ≤
                (ε + ρ) * observationScale t) ∧
              (∀ j k, j ≠ k → ∀ x ∈ C j, ∀ y ∈ C k,
                (ε - 2 * ρ) * observationScale t ≤ dist (p.sender x) (p.sender y)) ∧
              (⋃ j, C j) ⊆ G ∧
              (sourceLaw d σ).real (G \ ⋃ j, C j) ≤ (N : ℝ) * (rareMassScale σ t * t ^ ξ) := by
  obtain ⟨δ, hδ, hpartition⟩ := eventually_partition_good d hs
  obtain ⟨K, hK, hlocal⟩ := near_localization d σ γ hγ
  refine ⟨δ, hδ, fun ε hε hεδ ρ ξ η hρ h2ρ hη hgap => ?_⟩
  obtain ⟨N, h⟩ := hpartition ε hε hεδ ρ ξ η K hρ h2ρ hK hgap
  refine ⟨N, ?_⟩
  filter_upwards [h, hlocal 1 zero_lt_one 1 zero_lt_one, near_mass_sandwich d hs hγ hη]
    with t hpartition hbudget hmass
  intro p G hp hG hloc hclip
  have hh : 1 / 4 * observationScale t = observationScale t / 4 := by ring
  have hprob := discardedProbability_sender σ t p.toNonSignaling
  rw [hh] at hprob
  have htrack := (hbudget p.toNonSignaling hp).2.2.2.2.discarded
  unfold Exclusion.discardMass at htrack
  rw [hh, mul_right_comm K _ t] at htrack
  refine hpartition p G (affineSlope σ t) (observationScale t / 4) hG hloc hclip ⟨?_, htrack⟩
  exact hprob.symm.le.trans (hmass p.toNonSignaling hp).2

end Journal.SeparatedCells

#print axioms Journal.SeparatedCells.eventually_partition_good
#print axioms Journal.SeparatedCells.eventually_partition_good_near
