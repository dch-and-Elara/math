import Gaussian.Main
import Gaussian.PhysicalGain
import Ensembles.FiniteTensorRealization

namespace Journal.Gaussian

open UniformSpace
open scoped Matrix TensorProduct ENNReal ComplexOrder

set_option maxHeartbeats 250000
set_option maxRecDepth 4096

/-- The standard-coordinate ket of a Bob-first bipartite amplitude. -/
noncomputable def amplitudeTensorKet {n : ℕ} (D : BipartiteAmplitude n n) :
    TensorHilbert (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let z : EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 (fun ij => D ij.2 ij.1)
  (b.tensorProduct b).repr.symm z

/-- The normal ensemble concentrated on the unit ket of the given amplitude. -/
noncomputable def amplitudePureTensorState {n : ℕ} (D : BipartiteAmplitude n n)
    (hD : ‖amplitudeTensorKet D‖ = 1) :
    NormalTensorEnsemble (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) where
  weight i := if i = 0 then 1 else 0
  weight_nonneg i := by split_ifs <;> norm_num
  weight_sum := by
    have h := hasSum_single (f := fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 0
      (fun i hi => ite_eq_right hi)
    simpa using h
  ket _ := amplitudeTensorKet D
  ket_norm _ := hD

private theorem amplitudeTensorKet_norm_of_trace {n : ℕ} (D : BipartiteAmplitude n n)
    (htrace : (D * Dᴴ).trace = 1) : ‖amplitudeTensorKet D‖ = 1 := by
  let z : EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 (fun ij => D ij.2 ij.1)
  have h := amplitude_reduced_trace D
  rw [htrace] at h
  have hsum := congrArg Complex.re h
  simp only [Complex.one_re, Complex.ofReal_re] at hsum
  have hz : ‖z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_comm.trans hsum.symm
  unfold amplitudeTensorKet
  rw [Completion.norm_coe, LinearIsometryEquiv.norm_map]
  change ‖z‖ = 1
  nlinarith [norm_nonneg z]

/-- The state of the actual finite-to-tensor realization depends only on
the common receiver density. The dependent equality identifies the entire
ensemble in the standard local coordinate spaces. -/
theorem FiniteQuantumPolicy.toNormalTensorPolicy_state_eq_amplitude {d n : ℕ}
    (p : FiniteQuantumPolicy d n) {ρ : QuantumMatrix n} (hρ : ρ.PosSemidef)
    (hp : p.rho = ρ) (hD : ‖amplitudeTensorKet (densitySteering hρ).amplitude‖ = 1) :
    HEq p.toNormalTensorPolicy.state (amplitudePureTensorState (densitySteering hρ).amplitude hD) := by
  subst ρ
  rfl

private theorem amplitude_rank_five {ρ D : QuantumMatrix 5}
    (hρ : ρ.PosDef) (hD : D * Dᴴ = ρ) : D.rank = 5 := by
  have hfull : ρ.rank = 5 := (Matrix.rank_of_isUnit ρ hρ.isUnit).trans (Fintype.card_fin 5)
  apply le_antisymm D.rank_le_width
  calc
    5 = ρ.rank := hfull.symm
    _ = (D * Dᴴ).rank := congrArg Matrix.rank hD.symm
    _ ≤ D.rank := Matrix.rank_mul_le_left _ _

private theorem fixedFive_density_trace {ρ : QuantumMatrix 5} {σ₀ : ℝ}
    (h : ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      nonsignalingValue 4 σ t < quantumValue 4 σ t ∧
        ∃ p : FiniteQuantumPolicy 4 5, p.rho = ρ ∧
          FiniteActionMoments σ p.toNonSignaling ∧
            policyCost σ t p.toNonSignaling < deterministicValue 4 σ t) :
    ρ.trace = 1 := by
  obtain ⟨ε, hε, hw⟩ := h (σ₀ + 1) (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨_, p, hp, _, _⟩ := hw (ε / 2) (by linarith) (by linarith)
  rw [← hp]
  exact p.rho_trace

private theorem normalDensityValue_le_tensor_witness (σ t : ℝ) {d n : ℕ}
    (p : FiniteQuantumPolicy d n) (h : FiniteActionMoments σ p.toNonSignaling) :
    normalDensityValue d σ t ≤ policyCost σ t p.toNormalTensorPolicy.toNonSignaling := by
  let q : {q : NormalDensityPolicy d // FiniteActionMoments σ q.toNonSignaling} :=
    ⟨p.toNormalDensityPolicy, h⟩
  exact iInf_le (fun r : {q : NormalDensityPolicy d // FiniteActionMoments σ q.toNonSignaling} =>
    policyCost σ t r.1.toNonSignaling) q

/-- The physical Gaussian separation in dimension four with a single pure
tensor state of Schmidt rank five for every eligible source and tariff. -/
theorem gaussianTrichotomyFixedPureFive :
    ∃ D : BipartiteAmplitude 5 5, D.rank = 5 ∧
      ∃ hD : ‖amplitudeTensorKet D‖ = 1, ∃ σ₀ > (1 : ℝ) / 2,
        ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
          nonsignalingValue 4 σ t < normalDensityValue 4 σ t ∧
            ∃ p : FiniteQuantumPolicy 4 5,
              HEq p.toNormalTensorPolicy.state (amplitudePureTensorState D hD) ∧
              FiniteActionMoments σ p.toNormalTensorPolicy.toNonSignaling ∧
              normalDensityValue 4 σ t ≤ policyCost σ t p.toNormalTensorPolicy.toNonSignaling ∧
              policyCost σ t p.toNormalTensorPolicy.toNonSignaling < randomizedValue 4 σ t := by
  obtain ⟨ρ, hρ, σ₀, hσ₀, hw⟩ := gaussianTrichotomyFixedFive
  let S := densitySteering hρ.posSemidef
  let D := S.amplitude
  have htrace : (D * Dᴴ).trace = 1 :=
    (congrArg Matrix.trace S.reduced).trans (fixedFive_density_trace hw)
  have hD := amplitudeTensorKet_norm_of_trace D htrace
  refine ⟨D, amplitude_rank_five hρ S.reduced, hD, σ₀, hσ₀, fun σ hσ => ?_⟩
  obtain ⟨ε, hε, h⟩ := hw σ hσ
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  obtain ⟨hNS, p, hρp, hmoment, hcost⟩ := h t ht htε
  refine ⟨(unrestrictedQuantumValue_eq 4 σ t ht.le).symm ▸ hNS, p, ?_, ?_, ?_, ?_⟩
  · exact p.toNormalTensorPolicy_state_eq_amplitude (ρ := ρ) hρ.posSemidef hρp hD
  · simpa only [FiniteQuantumPolicy.toNormalTensorPolicy_toNonSignaling] using hmoment
  · exact normalDensityValue_le_tensor_witness σ t p hmoment
  · simpa only [FiniteQuantumPolicy.toNormalTensorPolicy_toNonSignaling, randomizedValue_eq] using hcost

/-- The strict ordering of the physical nonsignalling, normal tensor and
randomized classical infima. -/
theorem gaussianPhysicalTrichotomy :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      nonsignalingValue 4 σ t < normalDensityValue 4 σ t ∧
      normalDensityValue 4 σ t < randomizedValue 4 σ t := by
  obtain ⟨_, _, _, σ₀, hσ₀, hw⟩ := gaussianTrichotomyFixedPureFive
  refine ⟨σ₀, hσ₀, fun σ hσ => ?_⟩
  obtain ⟨ε, hε, h⟩ := hw σ hσ
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  obtain ⟨hNS, _, _, _, hle, hlt⟩ := h t ht htε
  exact ⟨hNS, hle.trans_lt hlt⟩

end Journal.Gaussian
