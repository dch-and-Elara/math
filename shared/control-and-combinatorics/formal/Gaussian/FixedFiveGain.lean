import Gaussian.RealGain

namespace Journal.Gaussian
open Journal.Receiver Filter
open scoped ENNReal Topology ComplexOrder

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- The same density matrix works for every σ and every tariff in the displayed
family. The first-gain coefficient here is for the physical policy cost. -/
theorem fixedFive_realised_gain :
    ∃ ρ : QuantumMatrix 5, ρ.PosDef ∧ ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀,
      ∃ p : ℝ → FiniteQuantumPolicy 4 5,
        (∀ t, (p t).rho = ρ ∧ FiniteActionMoments σ (p t).toNonSignaling) ∧
        GainLower cheapLimit (actualGain σ (fun t => policyCost σ t (p t).toNonSignaling))
          (Cell.totalSteering (signalRadius σ)) ∧
        24 < Cell.totalSteering (signalRadius σ) := by
  obtain ⟨s, hs, hc⟩ := Cell.cell_steering_for_large_sigma
  refine ⟨rho,rho_posDef,s,hs,fun σ hσ => ?_⟩
  have h := hs.trans hσ
  have hcert : Cell.SteeringCertificate (signalRadius σ) := hc σ hσ
  obtain ⟨hp,m,hm,z,hz⟩ := gaussianScalarMaximum_spec h
  let γ := steeringWeight (signalRadius σ) Cell.activationWeight Cell.receiverWeight
  let m' := γ * m / Cell.activationWeight
  let z' := z - effortCoefficient σ * Real.log (γ / Cell.activationWeight)
  let r := signalRadius σ / 2
  have hr : 1 < r := by unfold r; linarith [signalRadius_gt_two h]
  have hm' : 0 < m' := div_pos (mul_pos (steeringWeight_pos _ _ _) hm) Cell.activationWeight_pos
  refine ⟨realised σ m' z' r, fun t => ⟨rfl,
    (witness_admissible σ m' z' t (nearestRule σ z' r t)).2.1⟩, ?_, hcert.strict_weight⟩
  have hl := realised_gain_lower h hcert hr hm' z'
  have hobj : cellObjective σ m' z' =
      Cell.totalSteering (signalRadius σ) * gaussianScalarGain σ m z := cell_objective_rescale h hm
  rw [hobj,hz,mul_div_cancel_right₀ _ hp.ne'] at hl
  exact hl

/-- An unconditional bound on the quantum infimum, independent of any
upper bound for four-dimensional spherical codes. -/
theorem quantumGain_gt_twentyFour :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀,
      GainLower cheapLimit (actualGain σ (quantumValue 4 σ)) (Cell.totalSteering (signalRadius σ)) ∧
      24 < Cell.totalSteering (signalRadius σ) ∧
      ∀ᶠ t in cheapLimit, 24 < actualGain σ (quantumValue 4 σ) t := by
  obtain ⟨_,_,s,hs,h⟩ := fixedFive_realised_gain
  refine ⟨s,hs,fun σ hσ => ?_⟩
  obtain ⟨p,hp,hl,h24⟩ := h σ hσ
  have hgain : GainLower cheapLimit (actualGain σ (quantumValue 4 σ))
      (Cell.totalSteering (signalRadius σ)) := by
    intro k hk
    have hg := (gaussianScalarMaximum_spec (hs.trans hσ)).1
    filter_upwards [hl k hk,firstGainScale_eventually_pos (σ := σ) hg] with t ht hscale
    let q : {p : FiniteQuantumPolicy 4 5 // FiniteActionMoments σ p.toNonSignaling} :=
      ⟨p t,(hp t).2⟩
    have hq : quantumValue 4 σ t ≤ policyCost σ t (p t).toNonSignaling :=
      (iInf_le _ 5).trans (iInf_le (fun r : {r : FiniteQuantumPolicy 4 5 //
        FiniteActionMoments σ r.toNonSignaling} => policyCost σ t r.1.toNonSignaling) q)
    have he := ENNReal.toReal_mono (policyCost_finite_of_moments (hp t).2).ne hq
    exact ht.trans_le (div_le_div_of_nonneg_right (sub_le_sub_left he _) hscale.le)
  exact ⟨hgain,h24,hgain 24 h24⟩

#print axioms fixedFive_realised_gain
#print axioms quantumGain_gt_twentyFour
end Journal.Gaussian
