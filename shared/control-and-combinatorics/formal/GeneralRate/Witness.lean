import GeneralRate.Miss
import GeneralRate.Source
import GeneralSteering.LowerBoundModel
import Gaussian.AffineSlope
import Posterior.Density

namespace Journal.GeneralRate

open Journal.Gaussian Journal.GeneralSteering Gaussian.Threshold MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

variable {d n N : ℕ}

noncomputable def backing (σ t : ℝ) (y : Signal d) : ℝ :=
  Journal.Posterior.observationPDF (affineSlope σ t * σ) y

theorem backing_measurable (σ t : ℝ) : Measurable (backing (d := d) σ t) := by
  unfold backing Journal.Posterior.observationPDF
  fun_prop

theorem backing_pos (σ t : ℝ) (y : Signal d) : 0 < backing σ t y :=
  Journal.Posterior.observationPDF_pos _ _

noncomputable def witnessSender (e : Fin N → Signal d) (σ : ℝ) (m z : Fin N → ℝ)
    (t : ℝ) : Sender d N :=
  plateauSender (affineSlope σ t) (centers e σ z (observationScale t))
    (sourceMode e σ m t) (sourceMode_measurable e σ m t)

noncomputable def witnessOffers (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (r t : ℝ) : OfferSchedule D (Signal d) :=
  nearestOffers D (centers e σ z (observationScale t)) (r * observationScale t)

noncomputable def witnessReceiver (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) : LocalActions d N :=
  plateauReceiver D (Journal.Posterior.gain (affineSlope σ t * σ))
    (centers e σ z (observationScale t)) (assignedMass e σ m t)
    (backing σ t) (backing_measurable σ t)

/-- The general finite-matrix physical witness, with source cells and
Gaussian receiver density specified by the model. -/
noncomputable def witness (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) : FiniteQuantumPolicy d n :=
  policy D (witnessSender e σ m z t) (witnessOffers D e σ z r t)
    (witnessReceiver D e σ m z t)

@[simp] theorem witness_rho (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) : (witness D e σ m z r t).rho = D.rho := rfl

theorem witness_finiteMoments (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) : FiniteActionMoments σ (witness D e σ m z r t).toNonSignaling :=
  plateauPolicy_finiteMoments D σ _ _ _ _ _ _ _ _ _
    (assignedMass_nonneg e σ m t) (fun y => (backing_pos σ t y).le)

theorem quantumValue_le_witness_cost (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) :
    quantumValue d σ t ≤ policyCost σ t (witness D e σ m z r t).toNonSignaling :=
  quantumValue_le_plateauPolicy_cost D σ t _ _ _ _ _ _ _ _ _
    (assignedMass_nonneg e σ m t) (fun y => (backing_pos σ t y).le)

theorem witness_active_prob (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) {i : Fin N} {x y : Signal d}
    (hx : x ∈ sourceCell e σ m t i) :
    (∑ v : Outcome N, bornWeight D ((witnessSender e σ m z t).mode x)
      ((witnessOffers D e σ z r t).labels y) (some i) v) = activationWeight D i := by
  change (∑ v : Outcome N, bornWeight D (sourceMode e σ m t x)
    ((witnessOffers D e σ z r t).labels y) (some i) v) = _
  rw [(sourceMode_iff e σ m t x i).2 hx, active_probability]

#print axioms witness_finiteMoments
#print axioms quantumValue_le_witness_cost
#print axioms witness_active_prob

end Journal.GeneralRate
