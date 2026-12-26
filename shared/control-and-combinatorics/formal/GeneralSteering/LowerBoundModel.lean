import GeneralSteering.Construction
import Gaussian.SteeringGain

namespace Journal.GeneralSteering

open Journal.Gaussian MeasureTheory Set
open scoped ENNReal BigOperators

variable {d n N : ℕ}

/-- An accepted active label contributes its full activation weight to the
physical action pair. The lower bound allows other latent labels to map
to the same pair of actions. -/
theorem joint_mass_at_accepted_label (D : SteeringData n N) (sender : Sender d N)
    (offers : OfferSchedule D (Signal d)) (receiver : LocalActions d N)
    {x y : Signal d} {i : Fin N} (hm : sender.mode x = some i)
    (hi : i ∈ offers.labels y) :
    ENNReal.ofReal (activationWeight D i) ≤
      (policy D sender offers receiver).joint (x, y) {(sender.action (some i) x, receiver.action (some i) y)} := by
  classical
  let S : Set (Signal d × Signal d) := {(sender.action (some i) x, receiver.action (some i) y)}
  let a (u v : Outcome N) : ℝ≥0∞ :=
    (ENNReal.ofReal (bornWeight D (sender.mode x) (offers.labels y) u v) •
      Measure.dirac (sender.action u x, receiver.action v y)) S
  have ha : a (some i) (some i) = ENNReal.ofReal (activationWeight D i) := by
    dsimp only [a]
    rw [hm, match_probability D hi, _root_.smul_apply, Measure.dirac_apply' _
      (measurableSet_singleton _)]
    simp [smul_eq_mul]
  calc
    _ = a (some i) (some i) := ha.symm
    _ ≤ ∑ v, a (some i) v :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
    _ ≤ ∑ u, ∑ v, a u v :=
      Finset.single_le_sum (f := fun u : Outcome N => ∑ v, a u v)
        (fun _ _ => zero_le) (Finset.mem_univ (some i))
    _ = _ := by
      rw [joint_atoms D sender offers receiver x y]
      simp only [a, S, _root_.sum_apply]

/-- The factor multiplying the scalar gain, read from the operational
activation and offer probabilities. -/
noncomputable def gainWeight (D : SteeringData n N) (a : ℝ) (i : Fin N) : ℝ :=
  steeringWeight a (activationWeight D i) (offerWeight D i)

/-- For any finite collection of positive-mass labels, the one-mode saddle
rescaling produces exactly the sum of the steering weights times the
scalar objective. The analytic estimate relating the objective to the
actual small-parameter cost is a separate step. -/
theorem sum_rescaled_mode_gain (D : SteeringData n N) (s : Finset (Fin N))
    {a b C θ K m z : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hC : C * (a - 2) = 1) (hθ : θ * a = a - 1)
    (hw : ∀ i ∈ s, 0 < activationWeight D i) :
    (∑ i ∈ s, steeringModeGain a b C θ K (activationWeight D i) (offerWeight D i)
      (gainWeight D a i * m / activationWeight D i)
      (z - C * Real.log (gainWeight D a i / activationWeight D i))) =
      (∑ i ∈ s, gainWeight D a i) * scalarModeGain a b C θ K m z := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact steeringModeGain_rescale hb (hw i hi) hm hC hθ

private theorem div_add_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (a + b) ≤ 1 := by
  by_cases h : a + b = 0
  · simp [h]
  · exact (div_le_one₀ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).2
      (le_add_of_nonneg_right hb)

/-- The explicit plateau and Gaussian-mixture actions are admissible under
the nonnegativity conditions on the source masses and reference density. -/
theorem plateauPolicy_finiteMoments (D : SteeringData n N) (σ senderSlope receiverSlope radius : ℝ)
    (center : Fin N → Signal d) (mass : Fin N → ℝ)
    (mode : Signal d → Outcome N) (hm : Measurable mode)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀)
    (hmass : ∀ i, 0 ≤ mass i) (hp : ∀ y, 0 ≤ p₀ y) :
    FiniteActionMoments σ (plateauPolicy D senderSlope receiverSlope radius center mass mode hm p₀ hp₀).toNonSignaling := by
  let M : ℝ := ∑ i, ‖center i‖ ^ 2
  let C := 2 * (senderSlope ^ 2 + receiverSlope ^ 2 + M)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hcenter (i : Fin N) : ‖center i‖ ^ 2 ≤ M :=
    Finset.single_le_sum (f := fun j : Fin N => ‖center j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hw (i : Fin N) : 0 ≤ activationWeight D i := by
    rw [← active_probability D ∅ i]
    exact Finset.sum_nonneg (fun _ _ => bornWeight_nonneg D (by simp [OrthogonalOffers]) _ _ _)
  have hβ (i : Fin N) : 0 ≤ offerWeight D i := (hw i).trans (activationWeight_le_offerWeight D i)
  change FiniteActionMoments σ (policy D (plateauSender senderSlope center mode hm)
    (nearestOffers D center radius) (plateauReceiver D receiverSlope center mass p₀ hp₀)).toNonSignaling
  apply finiteMoments_of_growth D _ _ _ _ hC
  · intro o x
    cases o with
    | none =>
      change ‖senderSlope • x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hs : senderSlope ^ 2 ≤ C := by dsimp only [C]; nlinarith [sq_nonneg senderSlope, sq_nonneg receiverSlope]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ‖x‖)]
    | some i =>
      change ‖center i‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)
      have he : M ≤ C := by dsimp only [C]; nlinarith [sq_nonneg senderSlope, sq_nonneg receiverSlope]
      nlinarith [hcenter i, mul_nonneg hC (sq_nonneg ‖x‖)]
  · intro o y
    have hs : 2 * receiverSlope ^ 2 ≤ C := by dsimp only [C]; nlinarith [sq_nonneg senderSlope]
    have hMC : 2 * M ≤ C := by dsimp only [C]; nlinarith [sq_nonneg senderSlope, sq_nonneg receiverSlope]
    cases o with
    | none =>
      change ‖receiverSlope • y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hle : receiverSlope ^ 2 ≤ C := by nlinarith [sq_nonneg receiverSlope]
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg ‖y‖)]
    | some i =>
      let A := offerWeight D i * p₀ y
      let B := activationWeight D i * mass i * (noiseLikelihood (y - center i)).toReal
      let α := A / (A + B)
      let β := B / (A + B)
      have hA : 0 ≤ A := mul_nonneg (hβ i) (hp y)
      have hB : 0 ≤ B := mul_nonneg (mul_nonneg (hw i) (hmass i)) ENNReal.toReal_nonneg
      have hα : 0 ≤ α := div_nonneg hA (add_nonneg hA hB)
      have hβ' : 0 ≤ β := div_nonneg hB (add_nonneg hA hB)
      have hα₁ : α ≤ 1 := div_add_le_one hA hB
      have hβ₁ : β ≤ 1 := by simpa only [β, add_comm B A] using div_add_le_one hB hA
      change ‖α • (receiverSlope • y) + β • center i‖ ^ 2 ≤ _
      have hn : ‖α • (receiverSlope • y) + β • center i‖ ≤ ‖receiverSlope • y‖ + ‖center i‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul β, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ']
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hα₁)
          (mul_le_of_le_one_left (norm_nonneg _) hβ₁)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hsum : (‖receiverSlope • y‖ + ‖center i‖) ^ 2 ≤
          2 * (‖receiverSlope • y‖ ^ 2 + ‖center i‖ ^ 2) := by
        nlinarith [sq_nonneg (‖receiverSlope • y‖ - ‖center i‖)]
      refine hsq.trans (hsum.trans ?_)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [hcenter i, mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ‖y‖)]

theorem quantumValue_le_plateauPolicy_cost (D : SteeringData n N)
    (σ t senderSlope receiverSlope radius : ℝ)
    (center : Fin N → Signal d) (mass : Fin N → ℝ)
    (mode : Signal d → Outcome N) (hm : Measurable mode)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀)
    (hmass : ∀ i, 0 ≤ mass i) (hp : ∀ y, 0 ≤ p₀ y) :
    quantumValue d σ t ≤
      policyCost σ t (plateauPolicy D senderSlope receiverSlope radius center mass mode hm p₀ hp₀).toNonSignaling := by
  let q := plateauPolicy D senderSlope receiverSlope radius center mass mode hm p₀ hp₀
  have hq := plateauPolicy_finiteMoments D σ senderSlope receiverSlope radius center mass mode hm p₀ hp₀ hmass hp
  exact (iInf_le _ n).trans
    (iInf_le (fun p : {p : FiniteQuantumPolicy d n // FiniteActionMoments σ p.toNonSignaling} =>
      policyCost σ t p.1.toNonSignaling) ⟨q, hq⟩)

#print axioms plateauPolicy_finiteMoments
#print axioms quantumValue_le_plateauPolicy_cost
#print axioms greedy_orthogonal
#print axioms OfferSchedule.rejected
#print axioms nearestOffers_missed_leading
#print axioms policy
#print axioms actualLaw_lintegral
#print axioms offers_hit_given_activation
#print axioms joint_mass_at_accepted_label
#print axioms sum_rescaled_mode_gain

end Journal.GeneralSteering
