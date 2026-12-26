import ClassicalAchieve.Penalty

namespace Journal.ClassicalAchieve

open Gaussian Gaussian.Threshold Journal.Receiver Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

def tracking (σ : ℝ) (p : DeterministicPolicy d) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂actualLaw σ p.toNonSignaling

def atom (y u v : Signal d) : ℝ≥0∞ :=
  noiseLikelihood (y-u) * ENNReal.ofReal (‖u-v‖ ^ 2)

theorem atom_measurable {X : Type*} [MeasurableSpace X] {y u v : X → Signal d}
    (hy : Measurable y) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => atom (y x) (u x) (v x)) :=
  ((noiseLikelihood_measurable d).comp (hy.sub hu)).mul ((hu.sub hv).norm.pow_const 2).ennreal_ofReal

theorem tracking_observation (σ : ℝ) (p : DeterministicPolicy d) :
    tracking σ p = ∫⁻ y, ∫⁻ x, atom y (p.sender x) (p.receiver y) ∂sourceLaw d σ := by
  unfold tracking
  rw [p.actualLaw_lintegral σ (by fun_prop)]
  exact lintegral_lintegral_swap (μ := sourceLaw d σ) (ν := volume)
    (f := fun x y => atom y (p.sender x) (p.receiver y))
    (atom_measurable measurable_snd (p.sender_measurable.comp measurable_fst)
      (p.receiver_measurable.comp measurable_snd)).aemeasurable

def affineTrackAt (σ t : ℝ) (y v : Signal d) : ℝ≥0∞ :=
  ∫⁻ x, atom y (affineSlope σ t • x) v ∂sourceLaw d σ

def affineTrack (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Signal d, affineTrackAt σ t y (baseAction σ t y)

private theorem affineTrackAt_measurable (σ t : ℝ) :
    Measurable (fun y : Signal d => affineTrackAt σ t y (baseAction σ t y)) := by
  unfold affineTrackAt
  exact (atom_measurable (y := fun xy : Signal d × Signal d => xy.2)
    measurable_snd (u := fun xy => affineSlope σ t • xy.1) (by fun_prop)
    ((baseAction_measurable σ t).comp measurable_snd)).lintegral_prod_left'

private theorem source_partition_bound (e : ι → Signal d) (σ m z r t : ℝ) (y : Signal d) :
    let v := (witness e σ m z r t).receiver y
    (∫⁻ x, atom y ((witness e σ m z r t).sender x) v ∂sourceLaw d σ) ≤
      affineTrackAt σ t y v + ∑ i, ENNReal.ofReal
        (active e σ m z t i y * ‖centres e σ z (observationScale t) i - v‖^2) := by
  classical
  intro v
  let s := plateaux e σ m t
  let k (i : ι) := atom y (centres e σ z (observationScale t) i) v
  have hs (i : ι) : MeasurableSet (s i) := assigned_measurable _ _ _ _ i
  have hpt (x : Signal d) :
      atom y ((witness e σ m z r t).sender x) v ≤
        atom y (affineSlope σ t • x) v + ∑ i, (s i).indicator (fun _ => k i) x := by
    by_cases hx : ∃ i, x ∈ s i
    · obtain ⟨i, hi⟩ := hx
      rw [sender_on hi]
      have h := Finset.single_le_sum (f := fun j => (s j).indicator (fun _ => k j) x)
        (fun _ _ => zero_le) (Finset.mem_univ i)
      rw [Set.indicator_of_mem hi] at h
      exact h.trans le_add_self
    · rw [sender_off (not_exists.mp hx)]
      exact le_self_add
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_left (atom_measurable measurable_const (by fun_prop) measurable_const),
    lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hs i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (hs i), lintegral_const, Measure.restrict_apply_univ]
  have hf : noiseLikelihood (y - centres e σ z (observationScale t) i) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hm : ENNReal.ofReal (mass e σ m t i) = sourceLaw d σ (s i) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  unfold k atom
  rw [ENNReal.ofReal_mul (active_nonneg e σ m z t i y), active,
    ENNReal.ofReal_mul (show 0 ≤ mass e σ m t i from measureReal_nonneg),
    ENNReal.ofReal_toReal hf, hm]
  ac_rfl

def offerTerm (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (overlapFactor (backing σ t y) (active e σ m z t i y) *
    ‖centres e σ z (observationScale t) i - baseAction σ t y‖ ^ 2)

def missTerm (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (active e σ m z t i y *
    missBound (height σ (observationScale t) z) (y - centres e σ z (observationScale t) i))

private theorem offerTerm_measurable (e : ι → Signal d) (σ m z t : ℝ) (i : ι) :
    Measurable (offerTerm e σ m z t i) := by
  have ha := backing_measurable (d := d) σ t
  have hb := active_measurable e σ m z t i
  have hc := baseAction_measurable (d := d) σ t
  unfold offerTerm overlapFactor
  fun_prop

private theorem missTerm_measurable (e : ι → Signal d) (σ m z t : ℝ) (i : ι) :
    Measurable (missTerm e σ m z t i) := by
  have hb := active_measurable e σ m z t i
  unfold missTerm missBound
  fun_prop

private theorem receiver_partition_bound (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) (y : Signal d) :
    let v := (witness e σ m z r t).receiver y
    affineTrackAt σ t y v + ∑ i, ENNReal.ofReal
      (active e σ m z t i y * ‖centres e σ z (observationScale t) i - v‖^2) ≤
    affineTrackAt σ t y (baseAction σ t y) +
      ∑ i, ((offers e σ z r t i).indicator (offerTerm e σ m z t i) y +
        (offers e σ z r t i)ᶜ.indicator (missTerm e σ m z t i) y) := by
  classical
  intro v
  let s := offers e σ z r t
  let B := fun i => active e σ m z t i y
  let c := centres e σ z (observationScale t)
  let A := backing σ t y
  let u := baseAction σ t y
  have hpost : affineTrackAt σ t y v = affineTrackAt σ t y u +
      ENNReal.ofReal (A * ‖v - u‖^2) := by
    unfold affineTrackAt atom u A baseAction
    rw [beta_eq_gain, Posterior.posterior_lintegral_square, ENNReal.ofReal_mul (backing_pos _ _ _).le,
      norm_sub_rev]
    rfl
  have hcentral : ENNReal.ofReal (A * ‖v - u‖^2) =
      ∑ i, (s i).indicator (fun _ => ENNReal.ofReal (A * ‖v-u‖^2)) y := by
    by_cases hy : ∃ i, y ∈ s i
    · obtain ⟨i, hi⟩ := hy
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi]
      · intro j _ hj
        exact Set.indicator_of_notMem (fun hj' =>
          Set.disjoint_left.mp (offered_disjoint c _ hj) hj' hi) _
      · simp
    · have hy' := not_exists.mp hy
      have hv : v = u := receiver_off hy'
      simp [hv, Set.indicator_of_notMem (hy' _)]
  rw [hpost, add_assoc, hcentral, ← Finset.sum_add_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  change (s i).indicator (fun _ => ENNReal.ofReal (A * ‖v-u‖^2)) y +
      ENNReal.ofReal (B i * ‖c i-v‖^2) ≤
    (s i).indicator (offerTerm e σ m z t i) y +
      (s i)ᶜ.indicator (missTerm e σ m z t i) y
  have ha : 0 ≤ A := (backing_pos σ t y).le
  have hb : 0 ≤ B i := active_nonneg e σ m z t i y
  by_cases hy : y ∈ s i
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      Set.indicator_of_notMem (show y ∉ (s i)ᶜ from fun h => h hy), add_zero,
      ← ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)),
      norm_sub_rev (c i) v]
    have hv : v = mixture e σ m z t i y := receiver_on hy
    rw [hv]
    exact (congrArg ENNReal.ofReal (twoPoint_tracking u (c i) ha hb)).le
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_add, zero_add,
      Set.indicator_of_mem (show y ∈ (s i)ᶜ from hy)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hb
    have H := miss_square_bound e he σ m z r t i (y-c i)
    change ‖c i - (witness e σ m z r t).receiver (c i + (y - c i))‖^2 ≤ _ at H
    rwa [show c i + (y-c i) = y by abel] at H

private theorem missTerm_integral (e : ι → Signal d) (σ m z r t : ℝ) (i : ι) :
    (∫⁻ y in (offers e σ z r t i)ᶜ, missTerm e σ m z t i y) =
      ENNReal.ofReal (missPenalty e σ m z r t i) := by
  classical
  let c := centres e σ z (observationScale t) i
  let W := mass e σ m t i
  let M := miss e σ z r (observationScale t) i
  let F := fun n : Signal d => ENNReal.ofReal (missBound (height σ (observationScale t) z) n)
  have hM := miss_measurable e σ z r (observationScale t) i
  have hO : MeasurableSet (offers e σ z r t i)ᶜ := (offered_measurable (centres e σ z (observationScale t)) (r * observationScale t) i).compl
  have hF : Measurable F := by unfold F missBound; fun_prop
  have hn (n : Signal d) : noiseLikelihood n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : 0 ≤ W := measureReal_nonneg
  have hpos (n : Signal d) : 0 ≤ missBound (height σ (observationScale t) z) n := by
    unfold missBound
    positivity
  rw [← lintegral_indicator hO]
  have hterm (y : Signal d) :
      (offers e σ z r t i)ᶜ.indicator (missTerm e σ m z t i) y =
      ENNReal.ofReal W * (noiseLikelihood (y-c) * M.indicator F (y-c)) := by
    have he : y-c ∈ M ↔ y ∈ (offers e σ z r t i)ᶜ := by
      change c + (y-c) ∉ offers e σ z r t i ↔ y ∉ offers e σ z r t i
      rw [show c + (y-c) = y by abel]
    by_cases hy : y-c ∈ M
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (he.mp hy)]
      unfold missTerm active
      rw [ENNReal.ofReal_mul (mul_nonneg hw ENNReal.toReal_nonneg), ENNReal.ofReal_mul hw,
        ENNReal.ofReal_toReal (hn _), mul_assoc]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (he.not.mp hy), mul_zero, mul_zero]
  simp_rw [hterm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal W * (∫⁻ y, (fun n => noiseLikelihood n * M.indicator F n) (y-c)) = _
  rw [lintegral_sub_right_eq_self (μ := volume) (fun n => noiseLikelihood n * M.indicator F n) c,
    ← physical_noise_test (hF.indicator hM), lintegral_indicator hM,
    ← ofReal_integral_eq_lintegral_ofReal (missBound_integrable _).restrict (ae_of_all _ hpos),
    ← ENNReal.ofReal_mul hw]
  rfl

/-- The offered overlap and missed-label integrals bound the real channel's
tracking loss relative to the isotropic affine baseline. -/
theorem witness_tracking_le (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) :
    tracking σ (witness e σ m z r t) ≤ affineTrack d σ t +
      ∑ i, (ENNReal.ofReal (singlePenalty e σ m z r t i) +
        ENNReal.ofReal (missPenalty e σ m z r t i)) := by
  classical
  rw [tracking_observation]
  refine (lintegral_mono fun y =>
    (source_partition_bound e σ m z r t y).trans (receiver_partition_bound e he σ m z r t y)).trans ?_
  have hs (i : ι) : MeasurableSet (offers e σ z r t i) := offered_measurable _ _ i
  have hg (i : ι) := (offerTerm_measurable e σ m z t i).indicator (hs i)
  have hh (i : ι) := (missTerm_measurable e σ m z t i).indicator (hs i).compl
  have hmeas (i : ι) : Measurable (fun y =>
      (offers e σ z r t i).indicator (offerTerm e σ m z t i) y +
      (offers e σ z r t i)ᶜ.indicator (missTerm e σ m z t i) y) := (hg i).add (hh i)
  rw [lintegral_add_left (affineTrackAt_measurable σ t),
    lintegral_finsetSum _ (fun i _ => hmeas i)]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_add_left (hg i), lintegral_indicator (hs i), lintegral_indicator (hs i).compl,
    missTerm_integral]
  exact add_le_add_left (offeredLoss_le e he σ m z r t i) _

end

end Journal.ClassicalAchieve
