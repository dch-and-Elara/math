
import Gaussian.GaussianModel

namespace Journal.Gaussian

open MeasureTheory
open scoped ENNReal

/-- All affine sender and receiver maps on the full Euclidean signal space. -/
structure AffinePolicy (d : ℕ) where
  senderLinear : Signal d →L[ℝ] Signal d
  senderConstant : Signal d
  receiverLinear : Signal d →L[ℝ] Signal d
  receiverConstant : Signal d

noncomputable def AffinePolicy.toDeterministic {d : ℕ} (p : AffinePolicy d) :
    DeterministicPolicy d where
  sender := fun x => p.senderLinear x + p.senderConstant
  receiver := fun y => p.receiverLinear y + p.receiverConstant
  sender_measurable := p.senderLinear.continuous.measurable.add measurable_const
  receiver_measurable := p.receiverLinear.continuous.measurable.add measurable_const

/-- The optimal affine cost J₀ in r2, before proving the small-t scalar
coordinate form of the minimizer. -/
noncomputable def affineValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : AffinePolicy d //
      FiniteActionMoments σ p.toDeterministic.toNonSignaling},
    policyCost σ t p.1.toDeterministic.toNonSignaling

theorem deterministicValue_le_affineValue (d : ℕ) (σ t : ℝ) :
    deterministicValue d σ t ≤ affineValue d σ t := by
  apply le_iInf
  intro p
  let q : {q : DeterministicPolicy d // FiniteActionMoments σ q.toNonSignaling} :=
    ⟨p.1.toDeterministic, p.2⟩
  change (⨅ r : {r : DeterministicPolicy d // FiniteActionMoments σ r.toNonSignaling},
    policyCost σ t r.1.toNonSignaling) ≤ policyCost σ t q.1.toNonSignaling
  exact iInf_le _ q

#print axioms deterministicValue_le_affineValue

end Journal.Gaussian
