import Gaussian.ClassicalAssembly

namespace Journal.Gaussian
open Filter
open scoped ENNReal Topology ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- A single strictly positive density matrix of size five suffices for all
the displayed source scales and tariffs, with no restriction on the
competing randomized classical policies. -/
theorem fixedFive_strict_advantage :
    ∃ ρ : QuantumMatrix 5, ρ.PosDef ∧ ∃ s > (1 : ℝ) / 2, ∀ σ > s,
      ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
        ∃ p : FiniteQuantumPolicy 4 5, p.rho = ρ ∧ FiniteActionMoments σ p.toNonSignaling ∧
          normalDensityValue 4 σ t ≤ policyCost σ t p.toNonSignaling ∧
          policyCost σ t p.toNonSignaling < randomizedValue 4 σ t := by
  obtain ⟨ρ,hρ,s,hs,h⟩ := fixedFive_realised_gain
  obtain ⟨r,hr,hc⟩ := physical_sphericalCodeNumber_four
  refine ⟨ρ,hρ,max s r,hs.trans_le (le_max_left _ _),fun σ hσ => ?_⟩
  obtain ⟨hs',hr'⟩ := max_lt_iff.mp hσ
  obtain ⟨p,hp,hl,h24⟩ := h σ hs'
  have hσ' := hs.trans hs'
  have hh : GainUpper cheapLimit (actualGain σ (deterministicValue 4 σ)) 24 := by
    have hu := (classicalFirstGain_iff_upper 4 hσ').mp (classicalFirstGain 4 (by decide) σ hσ')
    rw [hc σ hr', Nat.cast_ofNat] at hu
    exact hu
  have ht := firstGainScale_eventually_pos (σ := σ) (gaussianScalarMaximum_spec hσ').1
  unfold actualGain at hl hh
  have hq := eventually_cost_lt_of_gain_gap (affine := fun t => (affineValue 4 σ t).toReal)
    (left := fun t => (policyCost σ t (p t).toNonSignaling).toReal)
    (right := fun t => (deterministicValue 4 σ t).toReal) ht hl hh h24
  have hn : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ h _ => h⟩
  apply eventually_cheapLimit_iff.mp
  filter_upwards [hn,hq] with t ht hval
  rw [unrestrictedQuantumValue_eq _ _ _ ht.le,randomizedValue_eq]
  refine ⟨p t,(hp t).1,(hp t).2,?_,?_⟩
  · exact (iInf_le _ 5).trans (iInf_le
      (fun r : {r : FiniteQuantumPolicy 4 5 // FiniteActionMoments σ r.toNonSignaling} =>
        policyCost σ t r.1.toNonSignaling) ⟨p t,(hp t).2⟩)
  · by_contra! he
    exact hval.not_ge (ENNReal.toReal_mono (policyCost_finite_of_moments (hp t).2).ne he)

theorem strict_advantage_values :
    ∃ s > (1 : ℝ)/2, ∀ σ > s, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      normalDensityValue 4 σ t < randomizedValue 4 σ t := by
  obtain ⟨_,_,s,hs,h⟩ := fixedFive_strict_advantage
  refine ⟨s,hs,fun σ hσ => ?_⟩
  obtain ⟨ε,he,h'⟩ := h σ hσ
  refine ⟨ε,he,fun t ht ht' => ?_⟩
  obtain ⟨_,_,_,hl,hu⟩ := h' t ht ht'
  exact hl.trans_lt hu

/-- The quantum upper estimate is the only additional bound needed
for the second strict inequality, against nonsignalling policies. -/
theorem fixedFive_of_quantum_upper
    (hq : ∀ σ : ℝ, 1/2 < σ →
      ∃ p : Lenses.General.StrictCapData 1 (Real.arcsin (1/signalRadius σ)),
        GainUpper cheapLimit (relativeGain 4 σ (quantumValue 4 σ)) (capRatio p)) :
    GaussianTrichotomyFixedFiveTarget :=
  fixedFive_of_two_upper_bounds (fun σ hs =>
    (classicalFirstGain_iff_upper 4 hs).mp (classicalFirstGain 4 (by decide) σ hs)) hq

#print axioms fixedFive_strict_advantage
#print axioms strict_advantage_values
#print axioms fixedFive_of_quantum_upper
end Journal.Gaussian
