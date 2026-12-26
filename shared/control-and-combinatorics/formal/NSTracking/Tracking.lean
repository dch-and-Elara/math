import NSTracking.Core
import NSGain.Overlap

namespace Journal.NSGain

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Fractional MeasureTheory Set
open Journal.ClassicalAchieve (atom atom_measurable affineTrackAt affineTrack centres baseAction backing active mass)
open scoped BigOperators ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d n : ℕ}

private def centerAt (e : Fin n → Signal d) (σ z t : ℝ) (i : Fin n) : Signal d :=
  centres e σ z (observationScale t) i

private def overlapTerm (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) (i : Fin n)
    (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (overlapFactor (centralDensity w σ t i y) (activeDensity w e σ m z t i y) *
    ‖centerAt e σ z t i - baseAction σ t y‖ ^ 2)

private def missTerm (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) (i : Fin n)
    (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (activeDensity w e σ m z t i y * ClassicalAchieve.missBound
    (height σ (observationScale t) z) (y - centerAt e σ z t i))

private theorem overlapTerm_measurable (w : Weights n) (e : Fin n → Signal d)
    (σ m z t : ℝ) (i : Fin n) : Measurable (overlapTerm w e σ m z t i) := by
  have ha := ClassicalAchieve.backing_measurable (d := d) σ t
  have hb := ClassicalAchieve.active_measurable e σ m z t i
  have hc := ClassicalAchieve.baseAction_measurable (d := d) σ t
  unfold overlapTerm centralDensity activeDensity overlapFactor
  fun_prop

private theorem missTerm_measurable (w : Weights n) (e : Fin n → Signal d)
    (σ m z t : ℝ) (i : Fin n) : Measurable (missTerm w e σ m z t i) := by
  have hb := ClassicalAchieve.active_measurable e σ m z t i
  unfold missTerm activeDensity ClassicalAchieve.missBound
  fun_prop

private theorem marginal_tracking_eval (w : Weights n) (e : Fin n → Signal d)
    (σ m z r t : ℝ) (y : Signal d) :
    (∑ v : Outcome n, Core.recProb (schedule w e σ z r t) y v *
      Core.affineAt σ (affineSlope σ t) y ((receiver w e σ m z t).action v y)) =
      affineTrackAt σ t y (baseAction σ t y) + ∑ i : Fin n,
        (offerSet w e σ z r t i).indicator (fun v => ENNReal.ofReal
          (centralDensity w σ t i v * ‖(receiver w e σ m z t).action (some i) v - baseAction σ t v‖ ^ 2)) y := by
  classical
  let s := schedule w e σ z r t
  let b := receiver w e σ m z t
  let base := baseAction σ t y
  let C (v : Outcome n) := ENNReal.ofReal (backing σ t y * ‖b.action v y - base‖ ^ 2)
  have he : (∑ v : Outcome n, Core.recProb s y v * Core.affineAt σ (affineSlope σ t) y (b.action v y)) =
      ∑ v : Outcome n, Core.recProb s y v * (affineTrackAt σ t y base + C v) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    exact congrArg (Core.recProb s y v * ·) (affine_posterior σ t y (b.action v y))
  rw [he]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Core.recProb_total, one_mul]
  congr 1
  rw [Fintype.sum_option]
  have hnone : b.action none y = base := rfl
  have hC0 : C none = 0 := by simp [C, hnone]
  rw [hC0, mul_zero, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : y ∈ offerSet w e σ z r t i
  · have hs : i ∈ s.offers y := hi
    rw [indicator_of_mem hi]
    change ENNReal.ofReal (receiverMass w (s.offers y) (some i)) * C (some i) = _
    rw [receiverMass_some, ite_eq_left hs]
    simp only [C, b, base, centralDensity, mul_assoc, ENNReal.ofReal_mul (w.nonneg i)]
  · have hs : i ∉ s.offers y := hi
    rw [indicator_of_notMem hi]
    change ENNReal.ofReal (receiverMass w (s.offers y) (some i)) * C (some i) = _
    simp [hs]

private theorem sourceMass_eq_mass (e : Fin n → Signal d) (σ m t : ℝ) (i : Fin n) :
    Core.sourceMass σ (source e σ m t) i = mass e σ m t i := by
  unfold Core.sourceMass mass
  congr 1
  exact Set.ext (fun x => source_some e σ m t x i)

private theorem cast_activeDensity (w : Weights n) (e : Fin n → Signal d)
    (σ m z t : ℝ) (i : Fin n) (y : Signal d) :
    ENNReal.ofReal (activeDensity w e σ m z t i y) =
      ENNReal.ofReal (mass e σ m t i) * ENNReal.ofReal (w.mass i) * noiseLikelihood (y - centerAt e σ z t i) := by
  have hm : 0 ≤ mass e σ m t i := measureReal_nonneg
  unfold activeDensity active centerAt
  rw [ENNReal.ofReal_mul (w.nonneg i), ENNReal.ofReal_mul hm,
    ENNReal.ofReal_toReal (show noiseLikelihood _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  ac_rfl

private theorem source_bound_y (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ)
    (hmiss : ∀ (i : Fin n) (v : Outcome n) (q : Signal d),
      ‖centerAt e σ z t i - (receiver w e σ m z t).action v (centerAt e σ z t i + q)‖ ^ 2 ≤
        ClassicalAchieve.missBound (height σ (observationScale t) z) q) (y : Signal d) :
    Core.observationBound σ (affineSlope σ t) (source e σ m t) (schedule w e σ z r t)
      (centerAt e σ z t) (receiver w e σ m z t) y ≤ affineTrackAt σ t y (baseAction σ t y) +
      ∑ i : Fin n, ((offerSet w e σ z r t i).indicator (overlapTerm w e σ m z t i) y +
        (offerSet w e σ z r t i)ᶜ.indicator (missTerm w e σ m z t i) y) := by
  classical
  let s := schedule w e σ z r t
  let b := receiver w e σ m z t
  let c := centerAt e σ z t
  let z₀ := baseAction σ t y
  let S := offerSet w e σ z r t
  let A (i : Fin n) := centralDensity w σ t i y
  let B (i : Fin n) := activeDensity w e σ m z t i y
  unfold Core.observationBound
  rw [marginal_tracking_eval, add_assoc, ← Finset.sum_add_distrib]
  apply add_le_add_right
  refine Finset.sum_le_sum (fun i _ => ?_)
  change (S i).indicator (fun v => ENNReal.ofReal
    (centralDensity w σ t i v * ‖b.action (some i) v - baseAction σ t v‖ ^ 2)) y +
      ENNReal.ofReal (Core.sourceMass σ (source e σ m t) i) * ENNReal.ofReal (w.mass i) *
        Core.activeLoss s c b i y ≤
    (S i).indicator (overlapTerm w e σ m z t i) y + (S i)ᶜ.indicator (missTerm w e σ m z t i) y
  rw [sourceMass_eq_mass]
  have ha : 0 ≤ A i := mul_nonneg (w.nonneg i) (ClassicalAchieve.backing_pos σ t y).le
  have hb : 0 ≤ B i := mul_nonneg (w.nonneg i) (ClassicalAchieve.active_nonneg e σ m z t i y)
  by_cases hi : y ∈ S i
  · have hg : i ∈ s.offers y := hi
    rw [indicator_of_mem hi, indicator_of_mem hi,
      indicator_of_notMem (show y ∉ (S i)ᶜ from fun h => h hi), add_zero, Core.activeLoss, ite_eq_left hg]
    change ENNReal.ofReal (A i * ‖b.action (some i) y - z₀‖ ^ 2) +
      ENNReal.ofReal (mass e σ m t i) * ENNReal.ofReal (w.mass i) *
        (noiseLikelihood (y - c i) * ENNReal.ofReal (‖c i - b.action (some i) y‖ ^ 2)) ≤ _
    rw [← mul_assoc, ← cast_activeDensity, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)), norm_sub_rev (c i)]
    apply le_of_eq
    apply congrArg ENNReal.ofReal
    exact receiver_square_completion w e σ m z t i y
  · have hg : i ∉ s.offers y := hi
    rw [indicator_of_notMem hi, indicator_of_notMem hi, zero_add, zero_add,
      indicator_of_mem (show y ∈ (S i)ᶜ from hi), Core.activeLoss, ite_eq_right hg]
    let L := noiseLikelihood (y - c i) * ENNReal.ofReal
      (ClassicalAchieve.missBound (height σ (observationScale t) z) (y - c i))
    have hcond : (∑ v : Outcome n, Core.recProb s y v * atom y (c i) (b.action v y)) ≤ L := by
      calc
        _ ≤ ∑ v : Outcome n, Core.recProb s y v * L := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have h := hmiss i v (y - c i)
          change ‖c i - b.action v (c i + (y - c i))‖ ^ 2 ≤ _ at h
          rw [show c i + (y - c i) = y by abel] at h
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h) zero_le) zero_le
        _ = _ := by rw [← Finset.sum_mul, Core.recProb_total, one_mul]
    refine (mul_le_mul_of_nonneg_left hcond zero_le).trans_eq ?_
    unfold L missTerm
    rw [← mul_assoc, ← cast_activeDensity, ← ENNReal.ofReal_mul hb]

private theorem missTerm_restrict (w : Weights n) (e : Fin n → Signal d)
    (σ m z r t : ℝ) (i : Fin n) :
    (∫⁻ y in (offerSet w e σ z r t i)ᶜ, missTerm w e σ m z t i y) =
      ENNReal.ofReal (missPenalty w e σ m z r t i) := by
  classical
  let c := centerAt e σ z t i
  let M := missEvent w e σ z r (observationScale t) i
  let F := fun q : Signal d => ENNReal.ofReal (ClassicalAchieve.missBound (height σ (observationScale t) z) q)
  let a := w.mass i * mass e σ m t i
  have ha : 0 ≤ a := mul_nonneg (w.nonneg i) measureReal_nonneg
  have hM := missEvent_measurable w e σ z r (observationScale t) i
  have hF : Measurable F := by unfold F ClassicalAchieve.missBound; fun_prop
  have hO := (offerSet_measurable w e σ z r t i).compl
  rw [← lintegral_indicator hO]
  have hshift (y : Signal d) : (offerSet w e σ z r t i)ᶜ.indicator (missTerm w e σ m z t i) y =
      ENNReal.ofReal a * (noiseLikelihood (y - c) * M.indicator F (y - c)) := by
    have he : y - c ∈ M ↔ y ∈ (offerSet w e σ z r t i)ᶜ := by
      change y - c ∈ missEvent w e σ z r (observationScale t) i ↔ _
      rw [mem_missEvent_iff w e σ z r t i]
      change c + (y - c) ∉ offerSet w e σ z r t i ↔ y ∉ offerSet w e σ z r t i
      rw [show c + (y - c) = y by abel]
    by_cases hy : y - c ∈ M
    · rw [indicator_of_mem hy, indicator_of_mem (he.mp hy)]
      have hb : 0 ≤ activeDensity w e σ m z t i y :=
        mul_nonneg (w.nonneg i) (ClassicalAchieve.active_nonneg e σ m z t i y)
      change ENNReal.ofReal (activeDensity w e σ m z t i y *
          ClassicalAchieve.missBound (height σ (observationScale t) z) (y - c)) =
        ENNReal.ofReal (w.mass i * mass e σ m t i) * (noiseLikelihood (y - c) * F (y - c))
      rw [ENNReal.ofReal_mul hb, cast_activeDensity, ENNReal.ofReal_mul (w.nonneg i)]
      unfold F c
      ac_rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem (he.not.mp hy), mul_zero, mul_zero]
  simp_rw [hshift]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal a * (∫⁻ y, (fun q => noiseLikelihood q * M.indicator F q) (y - c)) = _
  rw [lintegral_sub_right_eq_self (μ := volume) (fun q => noiseLikelihood q * M.indicator F q) c,
    ← physical_noise_test (hF.indicator hM), lintegral_indicator hM,
    ← ofReal_integral_eq_lintegral_ofReal (ClassicalAchieve.missBound_integrable _).restrict
      (ae_of_all _ (fun _ => by unfold ClassicalAchieve.missBound; positivity)), ← ENNReal.ofReal_mul ha]
  rfl

private theorem affineTrack_readout_measurable (σ t : ℝ) :
    Measurable (fun y : Signal d => affineTrackAt σ t y (baseAction σ t y)) := by
  unfold affineTrackAt
  exact (atom_measurable (y := fun xy : Signal d × Signal d => xy.2)
    measurable_snd (u := fun xy => affineSlope σ t • xy.1) (by fun_prop)
    ((ClassicalAchieve.baseAction_measurable σ t).comp measurable_snd)).lintegral_prod_left'

theorem witness_tracking_le_of_miss_square (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ)
    (hmiss : ∀ (i : Fin n) (v : Outcome n) (q : Signal d),
      ‖centerAt e σ z t i - (receiver w e σ m z t).action v (centerAt e σ z t i + q)‖ ^ 2 ≤
      ClassicalAchieve.missBound (height σ (observationScale t) z) q) :
    tracking σ (witness w e σ m z r t) ≤ affineTrack d σ t +
      ∑ i, (overlapLoss w e σ m z r t i + ENNReal.ofReal (missPenalty w e σ m z r t i)) := by
  classical
  rw [witness_eq_policy]
  change Core.tracking σ (policy (source e σ m t) (schedule w e σ z r t)
    (plateauActions (affineSlope σ t) (centerAt e σ z t)) (receiver w e σ m z t)) ≤ _
  refine (Core.tracking_le_observationBound σ (affineSlope σ t) (source e σ m t)
    (schedule w e σ z r t) (centerAt e σ z t) (receiver w e σ m z t)).trans ?_
  refine (lintegral_mono (source_bound_y w e σ m z r t hmiss)).trans_eq ?_
  have hs (i : Fin n) := offerSet_measurable w e σ z r t i
  have hg (i : Fin n) := (overlapTerm_measurable w e σ m z t i).indicator (hs i)
  have hh (i : Fin n) := (missTerm_measurable w e σ m z t i).indicator (hs i).compl
  have hsum (i : Fin n) : Measurable (fun y =>
      (offerSet w e σ z r t i).indicator (overlapTerm w e σ m z t i) y +
        (offerSet w e σ z r t i)ᶜ.indicator (missTerm w e σ m z t i) y) := (hg i).add (hh i)
  rw [lintegral_add_left (affineTrack_readout_measurable σ t), lintegral_finsetSum _ (fun i _ => hsum i)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_add_left (hg i), lintegral_indicator (hs i), lintegral_indicator (hs i).compl,
    missTerm_restrict]
  rfl

/-- The actual fractional strategy's tracking loss is bounded by the affine
baseline, the overlap integrals on their offer sets, and the missed penalties. -/
theorem witness_tracking_le (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) :
    tracking σ (witness w e σ m z r t) ≤ affineTrack d σ t +
      ∑ i, (overlapLoss w e σ m z r t i + ENNReal.ofReal (missPenalty w e σ m z r t i)) := by
  apply witness_tracking_le_of_miss_square w e σ m z r t
  exact miss_square_bound w e he σ m z t

#print axioms witness_tracking_le

end
end Journal.NSGain
