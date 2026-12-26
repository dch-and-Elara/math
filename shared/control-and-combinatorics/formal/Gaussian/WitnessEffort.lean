import Gaussian.CellEffort
import Gaussian.AffineSlope
import Receiver.Admissibility

namespace Journal.Receiver

open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory
open scoped Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The directional masses in the actual encoder after earlier indices
have consumed overlaps. -/
noncomputable def assignedMass (σ m t : ℝ) (i : Label) :=
  (sourceLaw 4 σ).real (assigned signalDirection σ (fun _ => m) (observationScale t) i)

theorem assignedMass_limit {σ m : ℝ} (hs : 1 / 2 < σ) (hm : 0 < m) (i : Label) :
    Tendsto (fun t => assignedMass σ m t i / rareMassScale σ t) cheapLimit (𝓝 m) :=
  (assigned_mass_limit signalDirection (fun _ => m) hs signalDirection_unit
    signalDirection_injective i hm).comp observationScale_tendsto

noncomputable def affineSenderEffort (σ t : ℝ) :=
  ∫ x, ‖affineSlope σ t • x - x‖ ^ 2 ∂sourceLaw 4 σ

noncomputable def betaSlope (σ t : ℝ) :=
  (affineSlope σ t ^ 2 * σ ^ 2) / (1 + affineSlope σ t ^ 2 * σ ^ 2)

noncomputable def outputDensity (σ t : ℝ) (y : Signal 4) : ℝ :=
  let v := 1 + affineSlope σ t ^ 2 * σ ^ 2
  Real.exp (-‖y‖ ^ 2 / (2*v)) / (Real.sqrt (2 * Real.pi * v)) ^ 4

theorem outputDensity_meas (σ t : ℝ) : Measurable (outputDensity σ t) := by
  unfold outputDensity
  fun_prop

theorem outputDensity_nonneg (σ t : ℝ) (y : Signal 4) : 0 ≤ outputDensity σ t y := by
  unfold outputDensity
  dsimp
  positivity

/-- Candidates depend on the receiver observation only. -/
structure CandidateRule where
  list : Signal 4 → List Label
  measurable : ∀ l, MeasurableSet {y | list y = l}

noncomputable def witness (σ m z t : ℝ) (cs : CandidateRule) : FiniteQuantumPolicy 4 5 :=
  plateauPolicy (affineSlope σ t) (betaSlope σ t)
    (fun _ => height σ (observationScale t) z) (assignedMass σ m t)
    (sourceMode σ m (observationScale t)) (sourceMode_meas ..) cs.list cs.measurable
    (outputDensity σ t) (outputDensity_meas σ t)

theorem witness_admissible (σ m z t : ℝ) (cs : CandidateRule) :
    (witness σ m z t cs).rho = rho ∧ FiniteActionMoments σ (witness σ m z t cs).toNonSignaling ∧
    quantumValue 4 σ t ≤ policyCost σ t (witness σ m z t cs).toNonSignaling := by
  refine ⟨rfl, ?_, ?_⟩
  · exact plateauPolicy_finiteMoments σ _ _ _ _ _ _ _ _ _ _ (outputDensity_nonneg σ t)
      (fun i => measureReal_nonneg)
  · exact quantumValue_le_plateauPolicy σ t _ _ _ _ _ _ _ _ _ _ (outputDensity_nonneg σ t)
      (fun i => measureReal_nonneg)

/-- Effort contribution under the physical Born law. This identity is
independent of the receiver's candidate ordering. -/
theorem witness_effort_gain {σ m : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (z : ℝ)
    (cs : ℝ → CandidateRule) :
    Tendsto (fun t => (affineSenderEffort σ t -
      channelEffort σ (witness σ m z t (cs t)).toNonSignaling) / rareMassScale σ t) cheapLimit
      (𝓝 (120 * Cell.activationWeight * (signalRadius σ * m *
        (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z)))) := by
  let g := fun (t : ℝ) (i : Label) => senderImprovement σ (affineSlope σ t)
    (height σ (observationScale t) z • signalDirection i)
    (assigned signalDirection σ (fun _ => m) (observationScale t) i) / rareMassScale σ t
  let l := signalRadius σ * m * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m)) - z)
  have hg (i : Label) (_ : i ∈ Finset.univ) : Tendsto (fun t => g t i) cheapLimit (𝓝 l) :=
    senderImprovement_limit signalDirection (fun _ => m) hs signalDirection_unit
      signalDirection_injective i hm z (affineSlope_limit σ)
  have hsum := (tendsto_finsetSum Finset.univ hg).const_mul Cell.activationWeight
  have he : Cell.activationWeight * (∑ _i : Label, l) = 120 * Cell.activationWeight * l := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [he] at hsum
  apply hsum.congr
  intro t
  let R := observationScale t
  let o := OfferSchedule.ofCandidates (cs t).list (cs t).measurable
  let q := plateauReceiver (betaSlope σ t) (fun _ => height σ R z) (assignedMass σ m t)
    (outputDensity σ t) (outputDensity_meas σ t)
  have hc := cell_channelEffort σ m z R (affineSlope σ t) o q
  change affineSenderEffort σ t - channelEffort σ (witness σ m z t (cs t)).toNonSignaling = _ at hc
  rw [hc]
  unfold g
  rw [← Finset.sum_div, mul_div_assoc]

#print axioms witness_admissible
#print axioms witness_effort_gain
end Journal.Receiver

