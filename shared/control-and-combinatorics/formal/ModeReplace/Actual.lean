import ClassicalSets.Source
import Gaussian.PhysicalMass

namespace Journal.ModeReplace

open Gaussian Gaussian.Threshold ClassicalSets Replacement Coarse Filter MeasureTheory Set
open scoped Topology Function

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d : ℕ}

/-- Exact splitting of the original source integral into finitely many
disjoint pieces and the omitted part of the starting event. -/
theorem effortGain_finset_partition {ι : Type*} (σ t : ℝ) (u : Signal d → Signal d)
    {S : Set (Signal d)} (I : Finset ι) (T : ι → Set (Signal d))
    (hi : IntegrableOn (fun x => zeroGain (u x) x) S (sourceLaw d σ))
    (hT : ∀ i ∈ I, MeasurableSet (T i)) (hd : (I : Set ι).PairwiseDisjoint T)
    (hsub : ∀ i ∈ I, T i ⊆ S) :
    effortGain σ t u S = (∑ i ∈ I, effortGain σ t u (T i)) +
      effortGain σ t u (S \ ⋃ i ∈ I, T i) := by
  let U := ⋃ i ∈ I, T i
  let f : Signal d → ℝ := fun x => zeroGain (u x) x
  have hU : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet hT
  have hUS : U ⊆ S := iUnion₂_subset hsub
  have hsum : (∫ x in U, f x ∂sourceLaw d σ) = ∑ i ∈ I, ∫ x in T i, f x ∂sourceLaw d σ :=
    integral_biUnion_finset I hT hd fun i hi' => hi.mono_set (hsub i hi')
  have hdif : (∫ x in S \ U, f x ∂sourceLaw d σ) =
      (∫ x in S, f x ∂sourceLaw d σ) - ∫ x in U, f x ∂sourceLaw d σ :=
    setIntegral_sdiff hU hi hUS
  change t * (∫ x in S, f x ∂sourceLaw d σ) =
    (∑ i ∈ I, t * ∫ x in T i, f x ∂sourceLaw d σ) +
    t * ∫ x in S \ U, f x ∂sourceLaw d σ
  rw [← Finset.mul_sum, ← hsum, ← mul_add, hdif, add_sub_cancel]

private theorem retainedSource_bound {σ η ε t : ℝ} (hσ : 1/2 < σ) (hε : ε < 1/8)
    (hR : 0 < observationScale t) {p : DeterministicPolicy d}
    {x : Signal d} (hx : x ∈ retainedSource σ η ε t p) :
    ‖x‖ ≤ signalRadius σ * observationScale t ∧
      ‖p.sender x‖ ≤ (signalRadius σ + 1) * observationScale t := by
  have hgeom := retained_source_scaled_geometry hR hx
  have hsrc := (div_le_iff₀ hR).mp hgeom.2.1
  have hsend := (div_lt_iff₀ hR).mp hgeom.2.2.2.1
  have ha := signalRadius_gt_two hσ
  exact ⟨hsrc.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le),
    hsend.le.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩

private theorem retainedSource_gain_integrableOn {σ η ε t : ℝ} (hσ : 1/2 < σ) (hε : ε < 1/8)
    (hR : 0 < observationScale t) (p : DeterministicPolicy d) :
    IntegrableOn (fun x => zeroGain (p.sender x) x) (retainedSource σ η ε t p) (sourceLaw d σ) := by
  let B := (signalRadius σ + 1) * observationScale t
  have hm : Measurable (fun x => zeroGain (p.sender x) x) := by
    have := p.sender_measurable
    unfold zeroGain
    fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (3 * B^2)
  filter_upwards [ae_restrict_mem (retainedSource_measurable σ η ε t p)] with x hx
  obtain ⟨hX, hU⟩ := retainedSource_bound hσ hε hR hx
  have hXB : ‖x‖ ≤ B := hX.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  have hX₂ := pow_le_pow_left₀ (norm_nonneg _) hXB 2
  have hU₂ : ‖p.sender x‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
  exact (zeroGain_bound _ _).trans (by linarith only [hX₂, hU₂])

private theorem effortGain_omitted_le (σ t a R δ P : ℝ) (p : DeterministicPolicy d)
    {A : Set (Signal d)} (ht : 0 ≤ t) (hA : MeasurableSet A)
    (hi : IntegrableOn (fun x => zeroGain (p.sender x) x) A (sourceLaw d σ))
    (hX : ∀ x ∈ A, ‖x‖ ≤ a * R) (hm : (sourceLaw d σ).real A * R^2 ≤ δ * P) :
    effortGain σ t p.sender A ≤ a^2 * δ * (t * P) := by
  have hpt (x : Signal d) (hx : x ∈ A) : zeroGain (p.sender x) x ≤ (a * R)^2 := by
    unfold zeroGain
    exact (sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hX x hx) 2)
  unfold effortGain
  calc
    _ ≤ t * ∫ _x in A, (a * R)^2 ∂sourceLaw d σ :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on hi (integrable_const _) hA hpt) ht
    _ = t * a^2 * ((sourceLaw d σ).real A * R^2) := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    _ ≤ t * a^2 * (δ * P) := mul_le_mul_of_nonneg_left hm (mul_nonneg ht (sq_nonneg _))
    _ = _ := by ring

/-- Uniform replacement on the actual retained source. The separate errors
are at most δtP for replacement and a²δtP for omission. -/
theorem retained_effortGain_replace_finset (d : ℕ) {σ γ η ε δ : ℝ}
    (hσ : 1/2 < σ) (hγ : 0 < γ) (hε : ε < 1/8) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : DeterministicPolicy d, NearGain σ γ t p.toNonSignaling →
      ∀ {ι : Type*} (I : Finset ι) (T : ι → Set (Signal d)) (z : ι → Signal d),
        let S := retainedSource σ η ε t p
        let R := observationScale t
        let P := rareMassScale σ t
        (∀ i ∈ I, MeasurableSet (T i)) →
        (I : Set ι).PairwiseDisjoint T →
        (∀ i ∈ I, T i ⊆ S) →
        (sourceLaw d σ).real (S \ ⋃ i ∈ I, T i) * R^2 ≤ δ * P →
        (∀ i ∈ I, ∀ x ∈ T i, dist (p.sender x) (z i) ≤ t^(1/8 : ℝ)) →
        effortGain σ t p.sender S ≤
          (∑ i ∈ I, effortGain σ t (fun _ => z i) (T i)) +
            (1 + signalRadius σ ^ 2) * δ * (t * P) := by
  let a := signalRadius σ
  let M := a + 1
  let K := 4 * M + 1
  have ha : 0 < a := (by norm_num : (0:ℝ) < 2).trans (signalRadius_gt_two hσ)
  have hM : 0 ≤ M := by unfold M; positivity
  have hK : 0 < K := by unfold K; positivity
  have hmass := near_power_error d hσ hγ (v := 1/8) (by norm_num) 1 (div_pos hδ hK)
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  filter_upwards [ht0, observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)), hmass]
    with t ht hR hmass
  intro p hp ι I T z
  dsimp only
  intro hT hd hsub hmiss hdist
  let R := observationScale t
  let P := rareMassScale σ t
  let D := t^(1/8 : ℝ)
  let S := retainedSource σ η ε t p
  let U := ⋃ i ∈ I, T i
  let μ := sourceLaw d σ
  let q := discardedProbability σ t p.toNonSignaling
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hD : 0 ≤ D := Real.rpow_nonneg ht.1.le _
  have hD1 : D ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
  have hS : MeasurableSet S := retainedSource_measurable σ η ε t p
  have hU : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet hT
  have hUS : U ⊆ S := iUnion₂_subset hsub
  have hi := retainedSource_gain_integrableOn hσ hε hRp p (η := η)
  have hb (i : ι) (hi' : i ∈ I) (x : Signal d) (hx : x ∈ T i) :
      ‖x‖ ≤ M * R ∧ ‖p.sender x‖ ≤ M * R ∧ ‖p.sender x - z i‖ ≤ D := by
    obtain ⟨hx', hu'⟩ := retainedSource_bound hσ hε hRp (hsub i hi' hx)
    exact ⟨hx'.trans (mul_le_mul_of_nonneg_right (by unfold M a; linarith) hRp.le),
      hu', by simpa only [dist_eq_norm] using hdist i hi' x hx⟩
  have hrep := sum_effortGain_sub_le σ p ht.1.le I T z hT hb
  have hmassSum : (∑ i ∈ I, μ.real (T i)) ≤ q := by
    rw [← measureReal_biUnion_finset hd hT (fun i _ => measure_ne_top μ (T i))]
    exact (measureReal_mono hUS (measure_ne_top μ S)).trans
      (retained_source_mass_le σ η ε t p)
  have hcoef : 4 * (M * R) + D ≤ K * R := by
    unfold K
    change 1 ≤ R at hR
    nlinarith only [hR, hD1]
  have hq : q * D * R ≤ (δ/K) * P := by
    simpa only [pow_one] using hmass p.toNonSignaling hp
  have hsmall : K * (R * D * q) ≤ δ * P := by
    calc
      _ = K * (q * D * R) := by ring
      _ ≤ K * ((δ/K) * P) := mul_le_mul_of_nonneg_left hq hK.le
      _ = _ := by field_simp [hK.ne']
  have hE : t * (4 * (M * R) + D) * D * (∑ i ∈ I, μ.real (T i)) ≤ δ * (t * P) := by
    calc
      _ ≤ t * (K * R) * D * q := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef ht.1.le) hD
        · exact hmassSum
        · exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
        · exact mul_nonneg (mul_nonneg ht.1.le (mul_nonneg hK.le hRp.le)) hD
      _ = t * (K * (R * D * q)) := by ring
      _ ≤ t * (δ * P) := mul_le_mul_of_nonneg_left hsmall ht.1.le
      _ = _ := by ring
  have hcovered : (∑ i ∈ I, effortGain σ t p.sender (T i)) ≤
      (∑ i ∈ I, effortGain σ t (fun _ => z i) (T i)) + δ * (t * P) := by
    have h := (le_abs_self _).trans (hrep.trans hE)
    linarith only [h]
  have hrest : effortGain σ t p.sender (S \ U) ≤ a^2 * δ * (t * P) :=
    effortGain_omitted_le σ t a R δ P p ht.1.le (hS.diff hU) (hi.mono_set sdiff_subset)
      (fun x hx => (retainedSource_bound hσ hε hRp hx.1).1) hmiss
  change effortGain σ t p.sender S ≤ _
  rw [effortGain_finset_partition σ t p.sender I T hi hT hd hsub]
  exact (add_le_add hcovered hrest).trans_eq (by unfold a; ring)

/-- The replacement bound for an arbitrary finite index type, including
the empty type. The eventual bound is uniform in the policy and partition. -/
theorem retained_effortGain_replace (d : ℕ) {σ γ η ε δ : ℝ}
    (hσ : 1/2 < σ) (hγ : 0 < γ) (hε : ε < 1/8) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : DeterministicPolicy d, NearGain σ γ t p.toNonSignaling →
      ∀ {I : Type*} [Fintype I] (T : I → Set (Signal d)) (z : I → Signal d),
        let S := retainedSource σ η ε t p
        let R := observationScale t
        let P := rareMassScale σ t
        (∀ i, MeasurableSet (T i)) →
        Pairwise (fun i j => Disjoint (T i) (T j)) →
        (∀ i, T i ⊆ S) →
        (sourceLaw d σ).real (S \ ⋃ i, T i) * R^2 ≤ δ * P →
        (∀ i, ∀ x ∈ T i, dist (p.sender x) (z i) ≤ t^(1/8 : ℝ)) →
        effortGain σ t p.sender S ≤
          (∑ i, effortGain σ t (fun _ => z i) (T i)) +
            (1 + signalRadius σ ^ 2) * δ * (t * P) := by
  classical
  filter_upwards [retained_effortGain_replace_finset d (η := η) hσ hγ hε hδ] with t ht
  intro p hp I _ T z
  dsimp only
  intro hT hd hsub hmiss hdist
  have hU : (⋃ i ∈ (Finset.univ : Finset I), T i) = ⋃ i, T i := by simp
  have hD : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint T := by
    intro i _ j _ hne
    exact hd hne
  exact ht p hp Finset.univ T z (fun i _ => hT i) hD
    (fun i _ => hsub i) (by simpa only [hU] using hmiss) (fun i _ => hdist i)

end

#print axioms retained_effortGain_replace_finset
#print axioms retained_effortGain_replace

end Journal.ModeReplace
