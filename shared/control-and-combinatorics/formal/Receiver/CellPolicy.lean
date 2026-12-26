import Receiver.BornLaw
import Gaussian.CellObjective

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- The 120 directions as elements of the original four-dimensional signal space. -/
noncomputable def signalDirection (i : Label) : Signal 4 :=
  WithLp.toLp 2 (Cell.direction i).get

theorem signalDirection_unit (i : Label) : ‖signalDirection i‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ k : Fin 4, ‖(Cell.direction i).get k‖ ^ 2) = 1
  simp_rw [Real.norm_eq_abs, sq_abs, sq]
  rw [Cell.sum_get_mul, Cell.direction_unit]
  norm_num

theorem signalDirection_injective : Function.Injective signalDirection := by
  intro i j h
  apply Cell.direction_injective
  have hk (k : Fin 4) : (Cell.direction i).get k = (Cell.direction j).get k :=
    congrArg (fun v : Signal 4 => v k) h
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  cases hi : Cell.direction i
  cases hj : Cell.direction j
  simp [hi, hj, Cell.Four.get] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem signal_dist (a : ℝ) (i j : Label) :
    dist (a • signalDirection i) (a • signalDirection j) =
      let Δ := Cell.scaledDifference a (Cell.direction i) (Cell.direction j)
      Real.sqrt (Δ.dot Δ) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  let Δ := Cell.scaledDifference a (Cell.direction i) (Cell.direction j)
  have hget (k : Fin 4) : (a • signalDirection i - a • signalDirection j) k = Δ.get k := by
    fin_cases k <;>
      simp [Δ, signalDirection, Cell.Four.get, Cell.scaledDifference, mul_sub]
  change Real.sqrt (∑ k : Fin 4, ‖(a • signalDirection i - a • signalDirection j) k‖ ^ 2) = _
  simp_rw [hget, Real.norm_eq_abs, sq_abs, sq]
  rw [Cell.sum_get_mul]

theorem projector_close_centres {a : ℝ} (hc : Cell.SteeringCertificate a)
    {i j : Label} (hne : i ≠ j) (hd : dist (a • signalDirection i) (a • signalDirection j) < 2) :
    projector i * projector j = 0 := by
  apply projector_conflict hc
  exact ⟨hne, signal_dist a i j ▸ hd⟩

/-- A caller may use any measurable refinement or priority rule for the rare
source regions. On label `i`, the active action is the fixed plateau `hᵢ eᵢ`. -/
noncomputable def plateauSender (slope : ℝ) (height : Label → ℝ)
    (mode : Signal 4 → Outcome) (hm : Measurable mode) : Sender 4 where
  mode := mode
  measurable_mode := hm
  action := fun o => match o with
    | none => fun x => slope • x
    | some i => fun _ => height i • signalDirection i
  measurable_action := by
    rintro (_ | i)
    · change Measurable (fun x : Signal 4 => slope • x)
      fun_prop
    · exact measurable_const

/-- The receiver decodes each offered label by the weighted Gaussian mixture,
using the affine action for the complementary outcome. The caller supplies
the measurable affine-output density `p₀` and full source masses `mass`. -/
noncomputable def plateauReceiver (slope : ℝ) (height mass : Label → ℝ)
    (p₀ : Signal 4 → ℝ) (hp₀ : Measurable p₀) : LocalActions 4 where
  action := fun o => match o with
    | none => fun y => slope • y
    | some i => fun y =>
      let center := height i • signalDirection i
      let A := Cell.receiverWeight * p₀ y
      let B := Cell.activationWeight * mass i * (noiseLikelihood (y - center)).toReal
      (A / (A + B)) • (slope • y) + (B / (A + B)) • center
  measurable_action := by
    rintro (_ | i)
    · change Measurable (fun y : Signal 4 => slope • y)
      fun_prop
    · let c := height i • signalDirection i
      have hl : Measurable (fun y : Signal 4 => (noiseLikelihood (y - c)).toReal) :=
        ((noiseLikelihood_measurable 4).comp (measurable_id.sub measurable_const)).ennreal_toReal
      have hA : Measurable (fun y => Cell.receiverWeight * p₀ y) := measurable_const.mul hp₀
      have hB : Measurable (fun y : Signal 4 =>
          Cell.activationWeight * mass i * (noiseLikelihood (y - c)).toReal) := measurable_const.mul hl
      have hbase : Measurable (fun y : Signal 4 => slope • y) := by fun_prop
      have hc : Measurable (fun _ : Signal 4 => c) := measurable_const
      exact ((hA.div (hA.add hB)).smul hbase).add ((hB.div (hA.add hB)).smul hc)

noncomputable def plateauPolicy (senderSlope receiverSlope : ℝ) (height mass : Label → ℝ)
    (mode : Signal 4 → Outcome) (hm : Measurable mode)
    (candidates : Signal 4 → List Label) (hc : ∀ l, MeasurableSet {y | candidates y = l})
    (p₀ : Signal 4 → ℝ) (hp₀ : Measurable p₀) : FiniteQuantumPolicy 4 5 :=
  policy (plateauSender senderSlope height mode hm) (OfferSchedule.ofCandidates candidates hc)
    (plateauReceiver receiverSlope height mass p₀ hp₀)

theorem plateauPolicy_fixed_rho (senderSlope receiverSlope : ℝ) (height mass : Label → ℝ)
    (mode : Signal 4 → Outcome) (hm : Measurable mode)
    (candidates : Signal 4 → List Label) (hc : ∀ l, MeasurableSet {y | candidates y = l})
    (p₀ : Signal 4 → ℝ) (hp₀ : Measurable p₀) :
    (plateauPolicy senderSlope receiverSlope height mass mode hm candidates hc p₀ hp₀).rho = rho := rfl

/-- The objective with both coefficients read from the operational Born
marginals. Singleton offer sets may be used since each offered marginal is
independent of all the other offers. -/
noncomputable def bornCellObjective (σ m z : ℝ) : ℝ :=
  ∑ i : Label, steeringModeGain (signalRadius σ) (rareSlope σ)
    (effortCoefficient σ) (crossoverPower σ) (crossoverConstant σ)
    (∑ v : Outcome, bornWeight (some i) {i} (some i) v)
    (∑ u : Outcome, bornWeight (some i) {i} u (some i)) m z

theorem bornCellObjective_eq (σ m z : ℝ) : bornCellObjective σ m z = cellObjective σ m z := by
  unfold bornCellObjective cellObjective
  apply Finset.sum_congr rfl
  intro i _
  rw [active_probability, offered_probability (some i) (Finset.mem_singleton_self i),
    Cell.substate_trace, Cell.receiver_projection_trace]

/-- At sufficiently large fixed source scale, the concrete complex Born
witness has the same strict objective inequality as the 120-direction certificate. -/
theorem rank_five_born_cell_objective :
    rho.PosDef ∧ rho.rank = 5 ∧ rho.trace = 1 ∧ purification.rank = 5 ∧ purificationᴴ * purification = rho ∧
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀,
      Cell.SteeringCertificate (signalRadius σ) ∧
      (∀ i j : Label, i ≠ j →
        dist ((signalRadius σ) • signalDirection i) ((signalRadius σ) • signalDirection j) < 2 →
          projector i * projector j = 0) ∧
      ∃ m > 0, ∃ z, 24 * gaussianScalarMaximum σ < bornCellObjective σ m z := by
  obtain ⟨σ₀, h₀, h⟩ := cell_objective_strict
  refine ⟨rho_posDef, rho_rank, rho_trace, purification_rank, purification_reduced, σ₀, h₀, ?_⟩
  intro σ hσ
  obtain ⟨hc, m, hm, z, hz⟩ := h σ hσ
  refine ⟨hc, fun _ _ hne hd => projector_close_centres hc hne hd, m, hm, z, ?_⟩
  rwa [bornCellObjective_eq]

#print axioms signalDirection_injective
#print axioms projector_close_centres
#print axioms plateauPolicy_fixed_rho
#print axioms bornCellObjective_eq
#print axioms rank_five_born_cell_objective

end Journal.Receiver
