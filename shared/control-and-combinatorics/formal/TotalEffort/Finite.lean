import ActiveBins.Basic
import BinEffort.Physical
import QuantumOrder.Physical

namespace Journal.TotalEffort

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Coarse Journal.Comparison
  Journal.SectorEffort Journal.SectorGrid Journal.ActiveBins Journal.Testing Journal.QuantumOrder
  Journal.QuantumGeometry Journal.SourceBins Journal.Profitable MeasureTheory Set
open scoped BigOperators Function InnerProductSpace

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ : ℝ}

abbrev binProbability (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)
    (j : ActiveIndex F κ i) : ℝ := (sourceLaw d σ).real (activeSet F κ i j)

abbrev rowState (p : FiniteQuantumPolicy d n) (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ)
    (i : F.Index) (j : ActiveIndex F κ i) : QuantumMatrix n :=
  retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) (F.mark i) (activeSet F κ i j)

/-- The physical transcripts in one retained fine cell and one full active source bin. -/
def binEvent (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)
    (j : ActiveIndex F κ i) : Set (Transcript d) :=
  F.event i ∩ (fun q : Transcript d => q.1.1) ⁻¹' activeSet F κ i j

theorem binEvent_eq_preimage (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)
    (j : ActiveIndex F κ i) :
    binEvent F κ i j = senderMark ⁻¹' (F.mark i ∩ Prod.fst ⁻¹' activeSet F κ i j) := rfl

theorem binEvent_measurable (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)
    (j : ActiveIndex F κ i) : MeasurableSet (binEvent F κ i j) := by
  rw [binEvent_eq_preimage]
  exact ((F.mark_measurable i).inter
    ((activeSet_measurable F κ i j).preimage measurable_fst)).preimage measurable_senderMark

theorem binEvent_disjoint (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)
    (ht : 0 < t) : Pairwise (Disjoint on binEvent F κ i) := by
  intro j k hjk
  exact Set.disjoint_left.mpr fun _ hj hk =>
    Set.disjoint_left.mp (activeSet_pairwiseDisjoint F κ i ht hjk) hj.2 hk.2

def omittedBinEvent (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) : Set (Transcript d) :=
  F.event i \ ⋃ j, binEvent F κ i j

theorem binEvent_mass (p : FiniteQuantumPolicy d n) (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ)
    (ht : 0 < t) (hP : 0 < rareMassScale σ t) (i : F.Index) (j : ActiveIndex F κ i) :
    binProbability F κ i j * (rowState p F κ i j).trace.re =
      (actualLaw σ p.toNonSignaling).real (binEvent F κ i j) := by
  rw [binEvent_eq_preimage]
  exact BinEffort.retainedConditionalBin_trace_mul_actualLaw σ p (F.mark_measurable i)
    (activeSet_measurable F κ i j) (activeSet_mass_pos F κ i ht hP j)

/-- The weighted row traces count disjoint physical events in the discarded region. -/
theorem sum_binProbability_mul_trace_le_discarded (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (ht : 0 < t) (hP : 0 < rareMassScale σ t) :
    (∑ i, ∑ j, binProbability F κ i j * (rowState p F κ i j).trace.re) ≤
      discardedProbability σ t p.toNonSignaling := by
  let A : F.Index → Set (Transcript d) := fun i => ⋃ j, binEvent F κ i j
  have hA (i : F.Index) : A i ⊆ F.event i := iUnion_subset fun _ => inter_subset_left
  have hd : Pairwise (Disjoint on A) := fun i k hik =>
    (F.event_pairwiseDisjoint hik).mono (hA i) (hA k)
  have hm (i : F.Index) : MeasurableSet (A i) := MeasurableSet.iUnion (binEvent_measurable F κ i)
  have hrow (i : F.Index) :
      (∑ j, binProbability F κ i j * (rowState p F κ i j).trace.re) =
        (actualLaw σ p.toNonSignaling).real (A i) := by
    simp_rw [binEvent_mass p F κ ht hP]
    exact (measureReal_iUnion_fintype (binEvent_disjoint F κ i ht)
      (binEvent_measurable F κ i) (fun _ => measure_ne_top _ _)).symm
  simp_rw [hrow]
  rw [← measureReal_iUnion_fintype hd hm (fun _ => measure_ne_top _ _), discardedProbability]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  refine iUnion_subset fun i q hq => ?_
  have hmark : senderMark q ∈ F.mark i := hA i hq
  rw [discarded_eq_preimage]
  exact F.mark_subset_discarded i hmark

def effortConstant (d : ℕ) (σ : ℝ) : ℝ := SignalGrid.gridConstant d + signalRadius σ + 2

private theorem gridConstant_nonneg (d : ℕ) : 0 ≤ SignalGrid.gridConstant d :=
  (Real.sqrt_nonneg _).trans (le_max_left _ _)

private theorem effortConstant_ge_band (d : ℕ) (σ : ℝ) :
    signalRadius σ + 2 ≤ effortConstant d σ := by
  unfold effortConstant
  linarith [gridConstant_nonneg d]

theorem effortConstant_pos (d : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < effortConstant d σ := by
  linarith [effortConstant_ge_band d σ, signalRadius_gt_two hσ]

private theorem mark_source_norm_le (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index)
    (hσ : 1 / 2 < σ) (hε : ε < 1 / 8) {m : SenderMark d} (hm : m ∈ F.mark i) :
    ‖m.1‖ ≤ effortConstant d σ * observationScale t :=
  ((F.mark_subset_retained i hm).2.2.1).trans
    (mul_le_mul_of_nonneg_right (by linarith [effortConstant_ge_band d σ, signalRadius_gt_two hσ])
      (Real.sqrt_nonneg _))

private theorem center_norm_le (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index)
    (hε : ε < 1 / 8) : ‖F.center i‖ ≤ effortConstant d σ * observationScale t := by
  have hm := F.mark_subset_retained i (F.representative_mark_mem i)
  have hu : ‖F.center i‖ < 2 * ‖(F.representative i).1.1‖ := (positive_effort_norms hm.1.2.2).2
  exact hu.le.trans ((mul_le_mul_of_nonneg_left hm.2.2.1 (by norm_num)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith [effortConstant_ge_band d σ]) (Real.sqrt_nonneg _)))

private theorem center_eq_height_smul (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index) :
    F.center i = ‖F.center i‖ • unitDirection (F.center i) := by
  simp only [unitDirection, smul_smul, mul_inv_cancel₀ (F.center_norm_pos i).ne', one_smul]

private theorem active_cellEffort_le (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ)
    (hσ : 1 / 2 < σ) (hε : ε < 1 / 8) (ht : 0 < t) (i : F.Index) (j : ActiveIndex F κ i) :
    cellEffort σ t (F.center i) (activeSet F κ i j) ≤
      t * (2 * effortConstant d σ ^ 2 * observationScale t ^ 2) * binProbability F κ i j := by
  let v := F.center i
  let H := ‖v‖
  let e := unitDirection v
  let C := effortConstant d σ
  let R := observationScale t
  let T := activeSet F κ i j
  have hH : H ≤ C * R := center_norm_le F i hε
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hpt (x : Signal d) (hx : x ∈ T) : zeroGain v x ≤ 2 * C ^ 2 * R ^ 2 := by
    have hproj : |⟪e, x⟫_ℝ| ≤ C * R :=
      (mem_projectionBand_iff.mp (sourceBin_subset_band e (sourceBandRadius σ t) (t ^ ζ) j.val hx)).trans
        (mul_le_mul_of_nonneg_right (effortConstant_ge_band d σ) hR)
    have hinner : 2 * H * ⟪e, x⟫_ℝ ≤ 2 * C ^ 2 * R ^ 2 := by
      calc
        _ ≤ 2 * H * (C * R) := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans hproj) (by positivity)
        _ ≤ (2 * (C * R)) * (C * R) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH (by norm_num)) (mul_nonneg (effortConstant_pos d hσ).le hR)
        _ = _ := by ring
    have hinner' : 2 * ⟪x, v⟫_ℝ = 2 * H * ⟪e, x⟫_ℝ := by
      rw [show v = H • e from center_eq_height_smul F i, real_inner_smul_right,
        real_inner_comm x e, mul_assoc]
    rw [Replacement.zeroGain_eq_inner, hinner']
    linarith only [sq_nonneg ‖v‖, hinner]
  have hi := setIntegral_mono_on (zeroGain_integrable σ v).integrableOn (integrable_const _)
    (activeSet_measurable F κ i j) hpt
  rw [setIntegral_const, smul_eq_mul] at hi
  unfold cellEffort
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans_eq (by ring)

private theorem binEvent_effort_le (p : FiniteQuantumPolicy d n) (F : FineSectors d s ρ σ η ε t ζ)
    (κ : ℝ) (hσ : 1 / 2 < σ) (hε : ε < 1 / 8) (ht : 0 < t) (hP : 0 < rareMassScale σ t)
    (hw : t ^ ζ ≤ observationScale t) (i : F.Index) (j : ActiveIndex F κ i) :
    t * effortOn σ p.toNonSignaling (binEvent F κ i j) ≤
      (rowState p F κ i j).trace.re * cellEffort σ t (F.center i) (activeSet F κ i j) +
        t * ((5 * effortConstant d σ ^ 2 + 2 * effortConstant d σ) * observationScale t * t ^ ζ) *
          (binProbability F κ i j * (rowState p F κ i j).trace.re) := by
  let C := effortConstant d σ
  let e := unitDirection (F.center i)
  let H := ‖F.center i‖
  have hc : H • e = F.center i := (center_eq_height_smul F i).symm
  have hcell (m : SenderMark d) (hm : m ∈ F.mark i) :
      ‖m.1‖ ≤ C * observationScale t ∧ ‖m.2 - H • e‖ ≤ C * t ^ ζ := by
    refine ⟨mark_source_norm_le F i hσ hε hm, ?_⟩
    rw [hc, ← dist_eq_norm]
    refine (bin_center_dist_le (F.bins i.1) i.2 (F.mark_signal_mem_bin hm)).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [C, effortConstant]; linarith [signalRadius_gt_two hσ])
      (Real.rpow_nonneg ht.le _)
  have herr := BinEffort.actualLaw_effort_bin_error σ p (F.mark_measurable i)
    (activeSet_measurable F κ i j) (activeSet_mass_pos F κ i ht hP j)
    (norm_unitDirection (F.center_norm_pos i)) (norm_nonneg _) (center_norm_le F i hε)
    (effortConstant_pos d hσ).le ht.le hw hcell (fun _ hx _ hy => activeSet_projection_diff F κ i hx hy)
  rw [hc, ← binEvent_eq_preimage, ← binEvent_mass p F κ ht hP] at herr
  unfold effortOn cellEffort
  have h := mul_le_mul_of_nonneg_left (abs_le.mp herr).2 ht.le
  linarith only [h]

private theorem omittedBinEvent_effort_le (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (hp : FiniteActionMoments σ p.toNonSignaling)
    (hσ : 1 / 2 < σ) (hε : ε < 1 / 8) (ht : 0 < t) (i : F.Index) :
    t * effortOn σ p.toNonSignaling (omittedBinEvent F κ i) ≤
      t * (effortConstant d σ ^ 2 * observationScale t ^ 2) *
        (actualLaw σ p.toNonSignaling).real (omittedBinEvent F κ i) := by
  have hm : MeasurableSet (omittedBinEvent F κ i) :=
    (F.event_measurable i).diff (MeasurableSet.iUnion (binEvent_measurable F κ i))
  have hi := setIntegral_mono_on (physicalPotential_integrable σ p.toNonSignaling hp).integrableOn
    (integrable_const (effortConstant d σ ^ 2 * observationScale t ^ 2)) hm
    (fun q hq => by
      have hx := mark_source_norm_le F i hσ hε (m := senderMark q) hq.1
      change ‖q.1.1‖ ≤ _ at hx
      unfold physicalPotential zeroGain
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg ‖q.2.1 - q.1.1‖])
  rw [setIntegral_const, smul_eq_mul] at hi
  unfold effortOn
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans_eq (by ring)

/-- A finite bound for the original effort sum. The three errors come from
cell replacement, omitted source bins, and the decrease in row traces. -/
theorem total_effort_le_finite (p : FiniteQuantumPolicy d n) (F : FineSectors d s ρ σ η ε t ζ)
    (κ : ℝ) (hp : FiniteActionMoments σ p.toNonSignaling) (hσ : 1 / 2 < σ) (hε : ε < 1 / 8)
    (ht : 0 < t) (hP : 0 < rareMassScale σ t) (hw : t ^ ζ ≤ observationScale t)
    (b : ∀ i : F.Index, ActiveIndex F κ i → ℝ)
    (hdrop : ∀ i j, 0 ≤ (rowState p F κ i j).trace.re - b i j) :
    t * (∑ i, effortOn σ p.toNonSignaling (F.event i)) ≤
      (∑ i, ∑ j, b i j * cellEffort σ t (F.center i) (activeSet F κ i j)) +
      t * ((5 * effortConstant d σ ^ 2 + 2 * effortConstant d σ) * observationScale t * t ^ ζ) *
        discardedProbability σ t p.toNonSignaling +
      t * (effortConstant d σ ^ 2 * observationScale t ^ 2) *
        (∑ i, (actualLaw σ p.toNonSignaling).real (omittedBinEvent F κ i)) +
      t * (2 * effortConstant d σ ^ 2 * observationScale t ^ 2) *
        (∑ i, ∑ j, binProbability F κ i j * ((rowState p F κ i j).trace.re - b i j)) := by
  let a := t * ((5 * effortConstant d σ ^ 2 + 2 * effortConstant d σ) * observationScale t * t ^ ζ)
  let r := t * (2 * effortConstant d σ ^ 2 * observationScale t ^ 2)
  have hsplit (i : F.Index) : effortOn σ p.toNonSignaling (F.event i) =
      (∑ j, effortOn σ p.toNonSignaling (binEvent F κ i j)) +
        effortOn σ p.toNonSignaling (omittedBinEvent F κ i) := by
    let A := ⋃ j, binEvent F κ i j
    have hi := (physicalPotential_integrable σ p.toNonSignaling hp).integrableOn (s := F.event i)
    have hs : A ⊆ F.event i := iUnion_subset fun _ => inter_subset_left
    have hm : MeasurableSet A := MeasurableSet.iUnion (binEvent_measurable F κ i)
    unfold effortOn omittedBinEvent
    have heq := setIntegral_sdiff hm hi hs
    rw [integral_iUnion_fintype (binEvent_measurable F κ i) (binEvent_disjoint F κ i ht)
      (fun _ => (physicalPotential_integrable σ p.toNonSignaling hp).integrableOn)] at heq
    linarith only [heq]
  have hrow (i : F.Index) (j : ActiveIndex F κ i) :
      t * effortOn σ p.toNonSignaling (binEvent F κ i j) ≤
        b i j * cellEffort σ t (F.center i) (activeSet F κ i j) +
        a * (binProbability F κ i j * (rowState p F κ i j).trace.re) +
        r * (binProbability F κ i j * ((rowState p F κ i j).trace.re - b i j)) := by
    have he := binEvent_effort_le p F κ hσ hε ht hP hw i j
    have hd := mul_le_mul_of_nonneg_left (active_cellEffort_le F κ hσ hε ht i j) (hdrop i j)
    dsimp only [a, r]
    linarith only [he, hd]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hrow i j
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have ho := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    omittedBinEvent_effort_le p F κ hp hσ hε ht i
  simp_rw [← Finset.mul_sum] at ho
  have ha : 0 ≤ a := by
    have := (effortConstant_pos d hσ).le
    have := Real.rpow_nonneg ht.le ζ
    have : 0 ≤ observationScale t := Real.sqrt_nonneg _
    dsimp only [a]
    positivity
  have hmass := mul_le_mul_of_nonneg_left (sum_binProbability_mul_trace_le_discarded p F κ ht hP) ha
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  dsimp only [a, r] at hs ho hmass
  linarith only [hs, ho, hmass]

end

end Journal.TotalEffort
