import Exclusion.Uniform
import Mathlib.Topology.Compactness.Compact

namespace Journal.Exclusion

open Journal.Gaussian Journal.Comparison Journal.Localization MeasureTheory Metric Filter Set
open scoped BigOperators Topology

variable {d : ℕ}

noncomputable def scaledPair (R : ℝ) (m : SenderMark d) : Signal d × Signal d :=
  (R⁻¹ • m.1, R⁻¹ • m.2)

/-- Discarded original sender marks whose scaled source and action belong to `F`. -/
noncomputable def discardedOn (F : Set (Signal d × Signal d)) (a κ t : ℝ) : Set (SenderMark d) :=
  {m | m ∈ discarded a (κ * observationScale t) ∧ scaledPair (observationScale t) m ∈ F}

theorem measurableSet_discardedOn {F : Set (Signal d × Signal d)} (hF : MeasurableSet F) (a κ t : ℝ) :
    MeasurableSet (discardedOn F a κ t) := by
  have hD : MeasurableSet (discarded (d := d) a (κ * observationScale t)) :=
    measurableSet_lt measurable_const (measurable_senderDisplacement a).norm
  exact hD.inter (hF.preimage (by unfold scaledPair; fun_prop))

noncomputable def discardedOnMass (σ κ t a : ℝ) (p : NonSignalingPolicy d) (F : Set (Signal d × Signal d)) : ℝ :=
  (senderLaw σ p).real (discardedOn F a κ t)

private theorem senderLaw_real_eq_actual (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    (senderLaw σ p).real A = (actualLaw σ p).real (senderMark ⁻¹' A) := by
  have hm := law_map_senderMark σ p (c := Prod.snd) measurable_snd
  rw [law_actual] at hm
  simp only [Measure.real, ← hm, Measure.map_apply measurable_senderMark hA]

theorem discardMass_eq_actual (σ κ t a : ℝ) (p : NonSignalingPolicy d) :
    discardMass σ κ t a p = (actualLaw σ p).real (retained a (κ * observationScale t))ᶜ := by
  have hD : MeasurableSet (discarded (d := d) a (κ * observationScale t)) :=
    measurableSet_lt measurable_const (measurable_senderDisplacement a).norm
  unfold discardMass
  rw [senderLaw_real_eq_actual σ p hD]
  congr 1
  ext s
  change κ * observationScale t < ‖s.2.1 - a • s.1.1‖ ↔ ¬ ‖s.2.1 - a • s.1.1‖ ≤ κ * observationScale t
  exact not_le.symm

theorem discardedOnMass_eq_actual (σ κ t a : ℝ) (p : NonSignalingPolicy d)
    {F : Set (Signal d × Signal d)} (hF : MeasurableSet F) :
    discardedOnMass σ κ t a p F = (actualLaw σ p).real
      ((retained a (κ * observationScale t))ᶜ ∩ (scaledPair (observationScale t) ∘ senderMark) ⁻¹' F) := by
  unfold discardedOnMass
  rw [senderLaw_real_eq_actual σ p (measurableSet_discardedOn hF a κ t)]
  congr 1
  ext s
  change (κ * observationScale t < ‖s.2.1 - a • s.1.1‖ ∧
      scaledPair (observationScale t) (senderMark s) ∈ F) ↔
    (¬ ‖s.2.1 - a • s.1.1‖ ≤ κ * observationScale t) ∧
      scaledPair (observationScale t) (senderMark s) ∈ F
  exact and_congr not_le.symm Iff.rfl

private theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ c > 0, ∀ i ∈ s, c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert i s hi hs =>
    obtain ⟨c, hc, hcs⟩ := hs (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨min (f i) c, lt_min (h i (Finset.mem_insert_self i s)) hc, ?_⟩
    intro j hj
    obtain rfl | hj := Finset.mem_insert.mp hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hcs j hj)

private theorem eventually_card_mul_rpow_le_one (n : ℕ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ t in cheapLimit, (n : ℝ) * t ^ v ≤ 1 := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpow : Tendsto (fun t : ℝ => t ^ v) cheapLimit (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hv.ne'] using
      (Real.continuousAt_rpow_const 0 v (Or.inr hv.le)).tendsto.comp ht
  have hlim : Tendsto (fun t : ℝ => (n : ℝ) * t ^ v) cheapLimit (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (n : ℝ)
  exact (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le

/-- Uniform exclusion on a compact set of scaled source/action pairs in the strict bad region.
    A smaller common exponent absorbs the number of boxes in the finite subcover. -/
theorem eventually_compact_discarded_mass_le (σ κ K B : ℝ) (hσ : 0 < σ) (_hκ : 0 < κ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) {F : Set (Signal d × Signal d)} (hF : IsCompact F)
    (hbad : ∀ m ∈ F, 0 < ‖m.1‖ ∧ 0 < ‖m.2‖ ∧ ‖m.2‖ < 1 + √(1 + ‖m.1‖ ^ 2 / σ ^ 2)) :
    ∃ v : ℝ, 0 < v ∧ ∃ a₀ > 0, ∃ b₀ > 0, ∀ᶠ t in cheapLimit, ∀ (a b : ℝ) (p : NonSignalingPolicy d),
      |a| ≤ a₀ → 0 ≤ b → b ≤ b₀ →
      (discardMass σ κ t a p = 0 ∨ t ^ B ≤ discardMass σ κ t a p) →
      CoarseBudget σ κ t a b K p → discardedOnMass σ κ t a p F ≤ discardMass σ κ t a p * t ^ v := by
  classical
  let boxes (m : F) : Box σ m.val.1 m.val.2 := Classical.choice <|
    exists_box σ ‖m.val.2‖ m.val.1 m.val.2 hσ (hbad m m.property).2.1
      (hbad m m.property).1 le_rfl (hbad m m.property).2.2
  let U (m : F) : Set (Signal d × Signal d) := (boxes m).source ×ˢ (boxes m).action
  have hcover : F ⊆ ⋃ m : F, U m := by
    intro m hm
    exact mem_iUnion.mpr ⟨⟨m, hm⟩, (boxes ⟨m, hm⟩).mem_source, (boxes ⟨m, hm⟩).mem_action⟩
  obtain ⟨S, hS⟩ := hF.elim_finite_subcover U (fun _ => isOpen_ball.prod isOpen_ball) hcover
  have hlocal (m : F) : ∃ aₘ bₘ : ℝ, 0 < aₘ ∧ 0 < bₘ ∧ ∀ᶠ t in cheapLimit,
      ∀ (a b : ℝ) (p : NonSignalingPolicy d), |a| ≤ aₘ → 0 ≤ b → b ≤ bₘ →
        (discardMass σ κ t a p = 0 ∨ t ^ B ≤ discardMass σ κ t a p) →
        CoarseBudget σ κ t a b K p → boxMass (boxes m) κ t a p ≤ discardMass σ κ t a p * t ^ (boxes m).v := by
    obtain ⟨aₘ, haₘ, bₘ, hbₘ, h⟩ := (boxes m).eventually_box_mass_le_small_slopes hσ κ K B hK hB
    exact ⟨aₘ, bₘ, haₘ, hbₘ, h⟩
  choose aₘ bₘ haₘ hbₘ hboxes using hlocal
  obtain ⟨a₀, ha₀, ha⟩ := exists_pos_le_finset S aₘ (fun m _ => haₘ m)
  obtain ⟨b₀, hb₀, hb⟩ := exists_pos_le_finset S bₘ (fun m _ => hbₘ m)
  obtain ⟨w, hw, hwb⟩ := exists_pos_le_finset S (fun m => (boxes m).v) (fun m _ => (boxes m).v_pos)
  let v := w / 2
  have hv : 0 < v := div_pos hw (by norm_num)
  have hvw : v + v = w := by dsimp [v]; ring
  have hfinite := (eventually_all_finset S).mpr (fun m _ => hboxes m)
  have htpos : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 := eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht, ht'⟩⟩
  refine ⟨v, hv, a₀, ha₀, b₀, hb₀, ?_⟩
  filter_upwards [hfinite, eventually_card_mul_rpow_le_one S.card hv, htpos] with t hfinite hcard ⟨ht, ht₁⟩
  intro a b p ha' hb' hb₀' hq hbudget
  let q := discardMass σ κ t a p
  have hq₀ : 0 ≤ q := ENNReal.toReal_nonneg
  have hsub : discardedOn F a κ t ⊆ ⋃ m ∈ S, boxEvent (boxes m) a κ t := by
    intro s hs
    obtain ⟨m, hm, hsm⟩ := mem_iUnion₂.mp (hS hs.2)
    exact mem_iUnion₂.mpr ⟨m, hm, hs.1, hsm.1, hsm.2⟩
  calc
    discardedOnMass σ κ t a p F ≤ (senderLaw σ p).real (⋃ m ∈ S, boxEvent (boxes m) a κ t) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ m ∈ S, boxMass (boxes m) κ t a p := measureReal_biUnion_finset_le S _
    _ ≤ ∑ _m ∈ S, q * t ^ w := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      exact (hfinite m hm a b p (ha'.trans (ha m hm)) hb' (hb₀'.trans (hb m hm)) hq hbudget).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁.le (hwb m hm)) hq₀)
    _ = (q * t ^ v) * ((S.card : ℝ) * t ^ v) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hvw, Real.rpow_add ht]
      ring
    _ ≤ q * t ^ v := mul_le_of_le_one_right (mul_nonneg hq₀ (Real.rpow_nonneg ht.le _)) hcard

end Journal.Exclusion

#print axioms Journal.Exclusion.eventually_compact_discarded_mass_le
#print axioms Journal.Exclusion.discardMass_eq_actual
#print axioms Journal.Exclusion.discardedOnMass_eq_actual
