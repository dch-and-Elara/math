import SignalGrid.Grid
import Profitable.Events
import Gaussian.Retention
import Gaussian.PhysicalMass

namespace Journal.QuantumBins

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Coarse Journal.Profitable Journal.SignalGrid
open MeasureTheory Filter Set
open scoped BigOperators Function Topology

noncomputable section

variable {d : ℕ}

/-- The physical transmitted signal, without rescaling. -/
def transmitted (q : Transcript d) : Signal d := q.2.1

theorem measurable_transmitted : Measurable (transmitted (d := d)) :=
  measurable_fst.comp measurable_snd

/-- Signal cells that each meet the given transcript event. Representatives carry
the actual source and both actions of a transcript in the cell. -/
structure Bins (A : Set (Transcript d)) (r s : ℝ) where
  measurable_event : MeasurableSet A
  count : ℕ
  cell : Fin count → Set (Signal d)
  representative : Fin count → Transcript d
  representative_mem : ∀ i, representative i ∈ A ∧ transmitted (representative i) ∈ cell i
  measurable_cell : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (Disjoint on cell)
  diameter_le : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y ≤ gridConstant d * r
  separation_le : ∀ i j, i ≠ j → ∀ x ∈ cell i, ∀ y ∈ cell j, s ≤ dist x y

def Bins.center {A : Set (Transcript d)} {r s : ℝ} (B : Bins A r s) (i : Fin B.count) : Signal d :=
  transmitted (B.representative i)

def Bins.region {A : Set (Transcript d)} {r s : ℝ} (B : Bins A r s) : Set (Signal d) := ⋃ i, B.cell i

def Bins.omitted {A : Set (Transcript d)} {r s : ℝ} (B : Bins A r s) : Set (Transcript d) :=
  A \ transmitted ⁻¹' B.region

theorem Bins.omitted_measurable {A : Set (Transcript d)} {r s : ℝ} (B : Bins A r s) :
    MeasurableSet B.omitted :=
  B.measurable_event.diff ((MeasurableSet.iUnion B.measurable_cell).preimage measurable_transmitted)

theorem Bins.omitted_subset {A : Set (Transcript d)} {r s : ℝ} (B : Bins A r s) : B.omitted ⊆ A :=
  sdiff_subset

theorem Bins.dist_center_le {A : Set (Transcript d)} {r s : ℝ} (B : Bins A r s) {i : Fin B.count}
    {q : Transcript d} (hq : transmitted q ∈ B.cell i) : dist (transmitted q) (B.center i) ≤ gridConstant d * r :=
  B.diameter_le i _ hq _ (B.representative_mem i).2

private theorem gridConstant_pos (d : ℕ) : 0 < gridConstant d :=
  (pow_pos (by norm_num : (0 : ℝ) < 3) d).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Apply the shifted grid to the pushforward of the restricted transcript law.
Cells with empty preimage in `A` can be removed without changing the omitted event. -/
theorem exists_bins_of_bounded_signal (μ : Measure (Transcript d)) [IsFiniteMeasure μ]
    {A : Set (Transcript d)} (hA : MeasurableSet A) {L r s : ℝ}
    (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r / 4)
    (hbounded : ∀ q ∈ A, ‖transmitted q‖ ≤ L) :
    ∃ B : Bins A r s, (B.count : ℝ) ≤ gridConstant d * (1 + L / r) ^ d ∧
      μ.real B.omitted ≤ gridConstant d * (s / r) * μ.real A := by
  classical
  let ν := (μ.restrict A).map transmitted
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hT : MeasurableSet {x : Signal d | L < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hsupp : ν {x | L < ‖x‖} = 0 := by
    rw [Measure.map_apply measurable_transmitted hT, Measure.restrict_apply (hT.preimage measurable_transmitted)]
    have he : transmitted ⁻¹' {x : Signal d | L < ‖x‖} ∩ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact (not_lt_of_ge (hbounded q hq.2)) hq.1
    rw [he, measure_empty]
  obtain ⟨a, F, _, _, hdisj, hdiam, hsep, hmass, hnum⟩ :=
    exists_separated_grid ν hL hr hs hsr hsupp
  let V := gridCell a L r s
  let K := F.filter fun k => (A ∩ transmitted ⁻¹' V k).Nonempty
  let e : Fin K.card ≃ ↑K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  have hnonempty (i : Fin K.card) : (A ∩ transmitted ⁻¹' V (e i).val).Nonempty :=
    (Finset.mem_filter.mp (e i).property).2
  choose q hq using hnonempty
  have hne (i j : Fin K.card) (hij : i ≠ j) : (e i).val ≠ (e j).val :=
    fun he => hij (e.injective (Subtype.ext he))
  let B : Bins A r s := {
    measurable_event := hA
    count := K.card
    cell := fun i => V (e i).val
    representative := q
    representative_mem := hq
    measurable_cell := fun i => gridCell_measurable a L r s (e i).val
    disjoint := fun i j hij => hdisj (hne i j hij)
    diameter_le := fun i => hdiam (e i).val
    separation_le := fun i j hij => hsep (e i).val (e j).val (hne i j hij) }
  refine ⟨B, (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hnum, ?_⟩
  let T := ⋃ k ∈ F, V k
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => gridCell_measurable a L r s k
  have hcover (x : Transcript d) (hx : x ∈ A) : transmitted x ∈ B.region ↔ transmitted x ∈ T := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨(e i).val, (Finset.mem_filter.mp (e i).property).1, hi⟩
    · intro h
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp h
      let k' : ↑K := ⟨k, Finset.mem_filter.mpr ⟨hk, ⟨x, hx, hxk⟩⟩⟩
      obtain ⟨i, hi⟩ := e.surjective k'
      exact mem_iUnion.mpr ⟨i, by
        change transmitted x ∈ V (e i).val
        rw [hi]
        exact hxk⟩
  have hO : B.omitted = transmitted ⁻¹' Tᶜ ∩ A := by
    ext x
    change (x ∈ A ∧ transmitted x ∉ B.region) ↔ (transmitted x ∉ T ∧ x ∈ A)
    by_cases hx : x ∈ A
    · simp [hx, hcover x hx]
    · simp [hx]
  have hreal : μ.real B.omitted = ν.real Tᶜ := by
    rw [hO, Measure.real, Measure.real, Measure.map_apply measurable_transmitted hTm.compl,
      Measure.restrict_apply (hTm.compl.preimage measurable_transmitted)]
  have htotal : ν.real univ = μ.real A := by
    simp only [ν, Measure.real, Measure.map_apply measurable_transmitted MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [hreal, ← htotal]
  exact hmass

/-- A uniform bound for the source radius, divided by `R`, on the retained event. -/
def sourceRadius (σ : ℝ) : ℝ := |signalRadius σ| + 1

theorem sourceRadius_pos (σ : ℝ) : 0 < sourceRadius σ := by
  unfold sourceRadius
  positivity

theorem retained_source_norm_le {σ η ε t : ℝ} (hε : ε < 1 / 8) (hR : 0 ≤ observationScale t)
    {q : Transcript d} (hq : q ∈ retainedEvent d σ η ε t) :
    ‖q.1.1‖ ≤ sourceRadius σ * observationScale t := by
  have h := (mem_retainedEvent.mp hq).2.2.1
  have hσ : signalRadius σ / 2 + ε ≤ sourceRadius σ := by
    unfold sourceRadius
    linarith only [le_abs_self (signalRadius σ), abs_nonneg (signalRadius σ), hε]
  exact h.trans (mul_le_mul_of_nonneg_right hσ hR)

theorem retained_signal_norm_le {σ η ε t : ℝ} (hε : ε < 1 / 8) (hR : 0 ≤ observationScale t)
    {q : Transcript d} (hq : q ∈ retainedEvent d σ η ε t) :
    ‖transmitted q‖ ≤ (2 * sourceRadius σ) * observationScale t := by
  have hp := (mem_profitableEvent.mp (mem_retainedEvent.mp hq).1).2.2
  have hu := (positive_effort_norms hp).2
  change ‖transmitted q‖ < 2 * ‖q.1.1‖ at hu
  calc
    _ ≤ 2 * ‖q.1.1‖ := hu.le
    _ ≤ 2 * (sourceRadius σ * observationScale t) :=
      mul_le_mul_of_nonneg_left (retained_source_norm_le hε hR hq) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

/-- The count constant depends only on the dimension and the source parameter. -/
def binCountConstant (d : ℕ) (σ : ℝ) : ℝ :=
  gridConstant d * (1 + 2 * sourceRadius σ) ^ d

theorem discarded_mass_bound {σ η ε t : ℝ} (p : NonSignalingPolicy d)
    {A : Set (Transcript d)} (hA : A ⊆ retainedEvent d σ η ε t) :
    (actualLaw σ p).real A ≤ discardedProbability σ t p := by
  exact measureReal_mono (fun _ hq => (mem_profitableEvent.mp (mem_retainedEvent.mp (hA hq)).1).1)
    (measure_ne_top _ _)

/-- Fine physical bins in any one measurable portion of `retainedEvent`. This
geometric statement is uniform over policies, retained parameters, and sectors. -/
theorem eventually_retained_signal_bins (d : ℕ) (σ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ (η ε : ℝ) (p : NonSignalingPolicy d) (A : Set (Transcript d)),
      ε < 1 / 8 → MeasurableSet A → A ⊆ retainedEvent d σ η ε t →
      ∃ B : Bins A (t ^ ζ) (t ^ (2 * ζ)),
        (B.count : ℝ) ≤ binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ)) ∧
        (actualLaw σ p).real B.omitted ≤ gridConstant d * t ^ ζ * discardedProbability σ t p := by
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpow : Tendsto (fun t : ℝ => t ^ ζ) cheapLimit (𝓝 0) := by
    simpa only [Real.zero_rpow hζ.ne', Function.comp_def] using
      (Real.continuousAt_rpow_const 0 ζ (Or.inr hζ.le)).tendsto.comp ht
  filter_upwards [ht0, hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with t ht hrsmall hR
  intro η ε p A hε hA hsub
  let r := t ^ ζ
  let s := t ^ (2 * ζ)
  let R := observationScale t
  let L := (2 * sourceRadius σ) * R
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by norm_num) (sourceRadius_pos σ).le) hR₀
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hsr : s = r * r := by dsimp only [s, r]; rw [two_mul, Real.rpow_add ht]
  have hratio : s / r = r := by rw [hsr, mul_div_cancel_right₀ _ hr.ne']
  have hsmall : s ≤ r / 4 := by
    rw [hsr]
    exact (mul_le_mul_of_nonneg_left hrsmall.le hr.le).trans_eq (by ring)
  obtain ⟨B, hnum, hmass⟩ := exists_bins_of_bounded_signal (actualLaw σ p) hA hL hr
    (by rw [hsr]; positivity) hsmall (fun q hq => retained_signal_norm_le hε hR₀ (hsub hq))
  have hscale : 1 ≤ R / r := (one_le_div₀ hr).mpr ((hrsmall.le.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans hR)
  have hcount : 1 + L / r ≤ (1 + 2 * sourceRadius σ) * (R / r) := by
    rw [show L / r = (2 * sourceRadius σ) * (R / r) by dsimp only [L]; ring, add_mul, one_mul]
    exact add_le_add hscale le_rfl
  have hcountpow : (R / r) ^ d = R ^ d * t ^ (-((d : ℝ) * ζ)) := by
    have hpowr : r ^ d = t ^ ((d : ℝ) * ζ) := by
      simpa only [mul_comm ζ (d : ℝ)] using (Real.rpow_mul_natCast ht.le ζ d).symm
    rw [div_pow, div_eq_mul_inv, hpowr,
      Real.rpow_neg ht.le]
  refine ⟨B, ?_, ?_⟩
  · calc
      _ ≤ gridConstant d * (1 + L / r) ^ d := hnum
      _ ≤ gridConstant d * ((1 + 2 * sourceRadius σ) * (R / r)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcount _) (gridConstant_pos d).le
      _ = _ := by rw [mul_pow, hcountpow, binCountConstant]; ring
  · rw [hratio] at hmass
    exact hmass.trans (mul_le_mul_of_nonneg_left (discarded_mass_bound p hsub)
      (mul_nonneg (gridConstant_pos d).le hr.le))

/-- A small actual mass on the retained event costs a negligible amount of positive
effort at the physical tariff. The assertion is uniform over measurable omitted sets. -/
theorem eventually_omitted_effort_le (d : ℕ) {σ γ ζ δ K : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hζ : 0 < ζ) (hδ : 0 < δ) (hK : 0 < K) :
    ∀ᶠ t in cheapLimit, ∀ (η ε : ℝ) (p : NonSignalingPolicy d) (E : Set (Transcript d)),
      ε < 1 / 8 → NearGain σ γ t p → MeasurableSet E → E ⊆ retainedEvent d σ η ε t →
      (actualLaw σ p).real E ≤ K * t ^ ζ * discardedProbability σ t p →
      t * (∫ q in E, physicalPotential q ∂actualLaw σ p) ≤ δ * t * rareMassScale σ t := by
  let M := sourceRadius σ
  have hM : 0 < M := sourceRadius_pos σ
  let B := M ^ 2 * K
  have hB : 0 < B := by unfold B; positivity
  have hsmall := near_power_error d hσ hγ hζ 2 (div_pos hδ hB)
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [hsmall, ht0] with t hsmall ht
  intro η ε p E hε hp hE hsub hmass
  let R := observationScale t
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hi : (∫ q in E, physicalPotential q ∂actualLaw σ p) ≤ (M * R) ^ 2 * (actualLaw σ p).real E := by
    calc
      _ ≤ ∫ _ in E, (M * R) ^ 2 ∂actualLaw σ p := by
        refine setIntegral_mono_on (physicalPotential_integrable σ p hp.moments).restrict (integrable_const _) hE ?_
        intro q hq
        exact (sub_le_self _ (sq_nonneg _)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (retained_source_norm_le hε hR (hsub hq)) 2)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hgain : (∫ q in E, physicalPotential q ∂actualLaw σ p) ≤ δ * rareMassScale σ t := by
    calc
      _ ≤ (M * R) ^ 2 * (K * t ^ ζ * discardedProbability σ t p) :=
        hi.trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg _))
      _ = B * (discardedProbability σ t p * t ^ ζ * R ^ 2) := by unfold B; ring
      _ ≤ B * ((δ / B) * rareMassScale σ t) := mul_le_mul_of_nonneg_left (hsmall p hp) hB.le
      _ = δ * rareMassScale σ t := by field_simp [hB.ne']
  exact (mul_le_mul_of_nonneg_left hgain ht.le).trans_eq (by ring)

/-- The actual fine grid and its negligible omission on any single retained sector. -/
theorem eventually_near_retained_signal_bins (d : ℕ) {σ γ ζ δ : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hζ : 0 < ζ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ (η ε : ℝ) (p : NonSignalingPolicy d) (A : Set (Transcript d)),
      ε < 1 / 8 → NearGain σ γ t p → MeasurableSet A → A ⊆ retainedEvent d σ η ε t →
      ∃ B : Bins A (t ^ ζ) (t ^ (2 * ζ)),
        (B.count : ℝ) ≤ binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ)) ∧
        (actualLaw σ p).real B.omitted ≤ gridConstant d * t ^ ζ * discardedProbability σ t p ∧
        t * (∫ q in B.omitted, physicalPotential q ∂actualLaw σ p) ≤ δ * t * rareMassScale σ t := by
  filter_upwards [eventually_retained_signal_bins d σ hζ,
    eventually_omitted_effort_le d hσ hγ hζ hδ (gridConstant_pos d)] with t hbins hsmall
  intro η ε p A hε hp hA hsub
  obtain ⟨B, hnum, hmass⟩ := hbins η ε p A hε hA hsub
  exact ⟨B, hnum, hmass, hsmall η ε p B.omitted hε hp B.omitted_measurable (B.omitted_subset.trans hsub) hmass⟩

/-- Fine bins can be selected in each of a uniformly bounded number of retained
sectors, with negligible effort on the union of the fine-grid omissions. -/
theorem eventually_near_retained_sector_bins (d : ℕ) {σ γ ζ δ : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hζ : 0 < ζ) (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ t in cheapLimit, ∀ (η ε : ℝ) (p : NonSignalingPolicy d) (n : ℕ) (A : Fin n → Set (Transcript d)),
      ε < 1 / 8 → NearGain σ γ t p → n ≤ N →
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ retainedEvent d σ η ε t) →
      ∃ B : ∀ i, Bins (A i) (t ^ ζ) (t ^ (2 * ζ)),
        (∀ i, ((B i).count : ℝ) ≤ binCountConstant d σ * observationScale t ^ d * t ^ (-((d : ℝ) * ζ)) ∧
          (actualLaw σ p).real (B i).omitted ≤ gridConstant d * t ^ ζ * discardedProbability σ t p) ∧
        t * (∫ q in ⋃ i, (B i).omitted, physicalPotential q ∂actualLaw σ p) ≤ δ * t * rareMassScale σ t := by
  let K := ((N : ℝ) + 1) * gridConstant d
  have hK : 0 < K := mul_pos (by positivity) (gridConstant_pos d)
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [eventually_retained_signal_bins d σ hζ, eventually_omitted_effort_le d hσ hγ hζ hδ hK, ht0]
    with t hbins hsmall ht
  intro η ε p n A hε hp hn hA
  choose B hnum hmass using fun i => hbins η ε p (A i) hε (hA i).1 (hA i).2
  let E := ⋃ i, (B i).omitted
  let ν := actualLaw σ p
  have hE : MeasurableSet E := MeasurableSet.iUnion fun i => (B i).omitted_measurable
  have hsub : E ⊆ retainedEvent d σ η ε t := iUnion_subset fun i => (B i).omitted_subset.trans (hA i).2
  have hcount : (n : ℝ) ≤ (N : ℝ) + 1 := (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
  have hmass' : ν.real E ≤ K * t ^ ζ * discardedProbability σ t p := by
    calc
      _ ≤ ∑ i, ν.real (B i).omitted := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, gridConstant d * t ^ ζ * discardedProbability σ t p :=
        Finset.sum_le_sum fun i _ => hmass i
      _ = (n : ℝ) * (gridConstant d * t ^ ζ * discardedProbability σ t p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) * (gridConstant d * t ^ ζ * discardedProbability σ t p) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg
          (mul_nonneg (gridConstant_pos d).le (Real.rpow_nonneg ht.le _)) measureReal_nonneg)
      _ = _ := by unfold K; ring
  exact ⟨B, fun i => ⟨hnum i, hmass i⟩, hsmall η ε p E hε hp hE hsub hmass'⟩

end
end Journal.QuantumBins

#print axioms Journal.QuantumBins.exists_bins_of_bounded_signal
#print axioms Journal.QuantumBins.eventually_retained_signal_bins
#print axioms Journal.QuantumBins.eventually_omitted_effort_le
#print axioms Journal.QuantumBins.eventually_near_retained_signal_bins
#print axioms Journal.QuantumBins.eventually_near_retained_sector_bins
