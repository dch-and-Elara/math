import Receiver.Moments

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory Set
open scoped BigOperators ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem ratio_unit_interval {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ A / (A + B) ∧ A / (A + B) ≤ 1 := by
  refine ⟨div_nonneg ha (add_nonneg ha hb), ?_⟩
  by_cases h : A + B = 0
  · simp [h]
  · exact (div_le_iff₀ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).mpr (by linarith)

private theorem square_growth {d : ℕ} {C H b : ℝ} (hH : 0 ≤ H)
    (hb : 2 * b ^ 2 ≤ C) (hHC : 2 * H ^ 2 ≤ C) {x v : Signal d}
    (hn : ‖v‖ ≤ |b| * ‖x‖ + H) : ‖v‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2) := by
  calc
    _ ≤ (|b| * ‖x‖ + H) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
    _ ≤ 2 * (|b| * ‖x‖) ^ 2 + 2 * H ^ 2 := by nlinarith only [sq_nonneg (|b| * ‖x‖ - H)]
    _ = 2 * b ^ 2 * ‖x‖ ^ 2 + 2 * H ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖x‖), hHC]

theorem plateauPolicy_finiteMoments (σ senderSlope receiverSlope : ℝ) (height mass : Label → ℝ)
    (mode : Signal 4 → Outcome) (hm : Measurable mode)
    (candidates : Signal 4 → List Label) (hc : ∀ l, MeasurableSet {y | candidates y = l})
    (p₀ : Signal 4 → ℝ) (hp₀ : Measurable p₀) (hp : ∀ y, 0 ≤ p₀ y) (hmass : ∀ i, 0 ≤ mass i) :
    FiniteActionMoments σ
      (plateauPolicy senderSlope receiverSlope height mass mode hm candidates hc p₀ hp₀).toNonSignaling := by
  let H : ℝ := ∑ i : Label, |height i|
  let C : ℝ := 2 * (senderSlope ^ 2 + receiverSlope ^ 2 + H ^ 2)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 0 ≤ C := by unfold C; positivity
  have hCs : 2 * senderSlope ^ 2 ≤ C := by unfold C; nlinarith [sq_nonneg receiverSlope, sq_nonneg H]
  have hCr : 2 * receiverSlope ^ 2 ≤ C := by unfold C; nlinarith [sq_nonneg senderSlope, sq_nonneg H]
  have hCH : 2 * H ^ 2 ≤ C := by unfold C; nlinarith [sq_nonneg senderSlope, sq_nonneg receiverSlope]
  have hheight (i : Label) : ‖height i • signalDirection i‖ ≤ H := by
    rw [norm_smul, signalDirection_unit, mul_one, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (height i)) (Finset.mem_univ i)
  unfold plateauPolicy
  apply finiteMoments_of_growth σ _ _ _ hC
  · intro u x
    apply square_growth hH hCs hCH
    cases u with
    | none =>
      change ‖senderSlope • x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      linarith
    | some i =>
      change ‖height i • signalDirection i‖ ≤ _
      exact (hheight i).trans (by linarith [mul_nonneg (abs_nonneg senderSlope) (norm_nonneg x)])
  · intro v y
    apply square_growth hH hCr hCH
    cases v with
    | none =>
      change ‖receiverSlope • y‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      linarith
    | some i =>
      let A := Cell.receiverWeight * p₀ y
      let B := Cell.activationWeight * mass i *
        (noiseLikelihood (y - height i • signalDirection i)).toReal
      have ha : 0 ≤ A := mul_nonneg Cell.receiverWeight_pos.le (hp y)
      have hb : 0 ≤ B := mul_nonneg (mul_nonneg Cell.activationWeight_pos.le (hmass i)) ENNReal.toReal_nonneg
      have hA := ratio_unit_interval ha hb
      have hB : 0 ≤ B / (A + B) ∧ B / (A + B) ≤ 1 := by
        simpa only [add_comm] using ratio_unit_interval hb ha
      change ‖(A / (A + B)) • (receiverSlope • y) +
        (B / (A + B)) • (height i • signalDirection i)‖ ≤ _
      apply (norm_add_le _ _).trans
      refine add_le_add ?_ ?_
      · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA.1]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hA.2
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hB.2).trans (hheight i)

/-- This witness is available to the actual quantum strategy infimum. -/
theorem quantumValue_le_plateauPolicy (σ t senderSlope receiverSlope : ℝ) (height mass : Label → ℝ)
    (mode : Signal 4 → Outcome) (hm : Measurable mode)
    (candidates : Signal 4 → List Label) (hc : ∀ l, MeasurableSet {y | candidates y = l})
    (p₀ : Signal 4 → ℝ) (hp₀ : Measurable p₀) (hp : ∀ y, 0 ≤ p₀ y) (hmass : ∀ i, 0 ≤ mass i) :
    quantumValue 4 σ t ≤ policyCost σ t
      (plateauPolicy senderSlope receiverSlope height mass mode hm candidates hc p₀ hp₀).toNonSignaling := by
  let p := plateauPolicy senderSlope receiverSlope height mass mode hm candidates hc p₀ hp₀
  let q : {p : FiniteQuantumPolicy 4 5 // FiniteActionMoments σ p.toNonSignaling} :=
    ⟨p, plateauPolicy_finiteMoments σ senderSlope receiverSlope height mass mode hm candidates hc p₀ hp₀ hp hmass⟩
  exact (iInf_le _ 5).trans (iInf_le (fun r : {p : FiniteQuantumPolicy 4 5 //
    FiniteActionMoments σ p.toNonSignaling} => policyCost σ t r.val.toNonSignaling) q)

#print axioms plateauPolicy_finiteMoments
#print axioms quantumValue_le_plateauPolicy

end Journal.Receiver
