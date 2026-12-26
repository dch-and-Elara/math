import Testing.Bins
import Testing.Dilation
import Testing.Conflict
import Testing.Moments
import Testing.TraceNorm
import Testing.Windows
import Testing.ReadoutCosts
import Testing.Retained

namespace Journal.Testing

open Matrix Journal.Gaussian Journal.Shorting Journal.KernelBound
open MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

variable {d n : ℕ}

/-- The same embedding works for coarsenings of the actual receiver measurement
at all selected sector observations. Compression preserves the original Born
weights on the output cells. -/
theorem strategy_sector_dilation {S I : Type*} [Fintype I]
    (p : FiniteQuantumMeasurements d n) (y : S → Signal d)
    (U : S → I → Set (Signal d)) (hU : ∀ s i, MeasurableSet (U s i))
    (hdisj : ∀ s, Pairwise (fun i j => Disjoint (U s i) (U s j))) :
    ∃ J : Matrix (Option I × Fin n) (Fin n) ℂ, Jᴴ * J = 1 ∧
      ∃ P : S → Option I → Mat (Option I × Fin n),
        (∀ s i, (P s i).IsHermitian) ∧
        (∀ s i, P s i * P s i = P s i) ∧
        (∀ s i j, i ≠ j → P s i * P s j = 0) ∧
        ∀ (s : S) (i : Option I), Jᴴ * P s i * J = sectorEffect p (y s) (U s) i := by
  classical
  exact common_naimark none (fun s => sectorEffect p (y s) (U s))
    (fun s => sectorEffect_posSemidef p (y s) (U s) (hU s))
    (fun s => sectorEffect_sum p (y s) (U s) (hU s) (hdisj s))

/-- Leakage of a dilated state is exactly the wrong-outcome weight of the
original effect. -/
theorem dilated_leakage_eq_wrong {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix m (Fin n) ℂ) (hJ : Jᴴ * J = 1) (A F : QuantumMatrix n) (P : Mat m)
    (hP : P * P = P) (hread : Jᴴ * P * J = F) :
    (leakage P (J * A * Jᴴ)).trace.re = tracePair A (1 - F) := by
  rw [trace_leakage hP, tracePair_dilation, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJ, hread]

/-- Isometric extension of a binary measurement to the common space. The
unused complement belongs to the complementary outcome. -/
theorem lifted_effect {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix m (Fin n) ℂ) (hJ : Jᴴ * J = 1) {F : QuantumMatrix n} (hF : IsEffect F) :
    IsEffect (J * F * Jᴴ) := by
  refine ⟨hF.1.mul_mul_conjTranspose_same J, ?_⟩
  have hQQ : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc J Jᴴ, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hQ : (J * Jᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self J
  have hz := (projection_effect hQ hQQ).2.add (hF.2.mul_mul_conjTranspose_same J)
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sub_add_sub_cancel] using hz

theorem lifted_effect_trace {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix m (Fin n) ℂ) (hJ : Jᴴ * J = 1) (A F : QuantumMatrix n) :
    tracePair (J * A * Jᴴ) (J * F * Jᴴ) = tracePair A F ∧
      tracePair (J * A * Jᴴ) (1 - J * F * Jᴴ) = tracePair A (1 - F) := by
  have hc : Jᴴ * (J * F * Jᴴ) * J = F := by
    rw [← Matrix.mul_assoc Jᴴ (J * F), ← Matrix.mul_assoc Jᴴ J F, hJ, one_mul,
      Matrix.mul_assoc F, hJ, mul_one]
  constructor
  · rw [tracePair_dilation, hc]
  · rw [tracePair_dilation, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJ, hc]

/-- Apply the common-reference construction to the actual conditional states.
The only bin assumption is the positive probability cutoff in §7.2. -/
theorem conditioned_strategy_caps {I : Type*} [Fintype I] {J : I → Type*}
    [∀ i, Fintype (J i)] (p : FiniteQuantumMeasurements d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] (S : I → Set (Signal d)) (T : ∀ i, J i → Set (Signal d))
    (hS : ∀ i, MeasurableSet (S i)) (P : I → QuantumMatrix n)
    (hP : ∀ i, (P i).IsHermitian) {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hp : ∀ i j, p₀ ≤ μ.real (T i j)) :
    let B i j := conditionalBinState p μ (S i) (T i j)
    let A' i := weightedRows (fun j => μ.real (T i j)) (fun j => compress (P i) (B i j))
    ∃ (ρ' : QuantumMatrix n) (hρ' : ρ'.PosSemidef),
      ρ' = commonReference γ p.rho (fun k : Sigma J => P k.1) (fun k => B k.1 k.2) ∧
      p.rho ≼ ρ' ∧
      (∀ i j, compress (P i) (B i j) ≼ ρ') ∧
      ∃ τ : I → QuantumMatrix n, ∀ i,
        (τ i).PosSemidef ∧ SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin) ∧
        τ i ≼ shorted ρ' hρ' (LinearMap.range (P i).toEuclideanLin) ∧
        τ i ≼ (γ * p₀)⁻¹ • A' i ∧ ∀ j, compress (P i) (B i j) ≼ (1 + γ) • τ i :=
  common_projected_caps p.rho p.rho_positive P
    (fun i j => conditionalBinState p μ (S i) (T i j)) (fun i j => μ.real (T i j))
    hγ hp₀ hP (fun i j => conditionalBinState_posSemidef p μ (T i j) (hS i))
    (fun i j => conditionalBinState_le_rho p μ (hS i) (hp₀.trans_le (hp i j))) hp

/-- A midpoint observation with a static tracking budget gives the corresponding
binary-test bound on the unnormalized bin states of the actual strategy. -/
theorem midpoint_errors_binStates (p : FiniteQuantumPolicy d n) (μ : Measure (Signal d))
    [IsFiniteMeasure μ] (y : Signal d) {S₁ S₂ U : Set (Signal d)} (T₁ T₂ : Set (Signal d))
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hU : MeasurableSet U)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hsep₁ : ∀ u ∈ S₁, ∀ v ∈ Uᶜ, δ ≤ ‖u - v‖ ^ 2)
    (hsep₂ : ∀ u ∈ S₂, ∀ v ∈ U, δ ≤ ‖u - v‖ ^ 2)
    (hcost : (∫⁻ x in T₁, staticCellTracking p x y S₁ ∂μ) +
      (∫⁻ x in T₂, staticCellTracking p x y S₂ ∂μ) ≤ ENNReal.ofReal (δ * ε)) :
    let A := binState p.toFiniteQuantumMeasurements μ S₁ T₁
    let B := binState p.toFiniteQuantumMeasurements μ S₂ T₂
    let F := p.bob.outcome y U
    tracePair A (1 - F) + tracePair B F ≤ ε := by
  let A := binState p.toFiniteQuantumMeasurements μ S₁ T₁
  let B := binState p.toFiniteQuantumMeasurements μ S₂ T₂
  let F := p.bob.outcome y U
  have hF := bob_outcome_effect p.toFiniteQuantumMeasurements y hU
  have hA := binState_posSemidef p.toFiniteQuantumMeasurements μ T₁ hS₁
  have hB := binState_posSemidef p.toFiniteQuantumMeasurements μ T₂ hS₂
  have h₁ := bin_test_error_le_tracking p μ y T₁ hS₁ hU.compl hsep₁
  have h₂ := bin_test_error_le_tracking p μ y T₂ hS₂ hU hsep₂
  rw [VectorMeasure.of_compl hU, p.bob_total y] at h₁
  have h := (add_le_add h₁ h₂).trans hcost
  change ENNReal.ofReal δ * ENNReal.ofReal (tracePair A (1 - F)) +
    ENNReal.ofReal δ * ENNReal.ofReal (tracePair B F) ≤ _ at h
  rw [← mul_add, ← ENNReal.ofReal_add (tracePair_nonneg hA hF.2) (tracePair_nonneg hB hF.1),
    ← ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ.le hε)] at h
  change tracePair A (1 - F) + tracePair B F ≤ ε
  by_contra! ht
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left ht hδ)

/-- An actual midpoint readout, moved to the common dilated space and compared
with the caps there, controls the square-root overlap of those caps. -/
theorem lifted_midpoint_overlap {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix m (Fin n) ℂ) (hJ : Jᴴ * J = 1) {A B F : QuantumMatrix n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hF : IsEffect F)
    {P Q τ υ : Mat m} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hτ : τ.PosSemidef) (hυ : υ.PosSemidef)
    {c M ε l₁ l₂ : ℝ} (hc : 0 ≤ c) (hMτ : τ.trace.re ≤ M) (hMυ : υ.trace.re ≤ M)
    (herr : tracePair A (1 - F) + tracePair B F ≤ ε)
    (hl₁ : 2 * Real.sqrt ((J * A * Jᴴ).trace.re) *
      Real.sqrt (tracePair (J * A * Jᴴ) (1 - P)) ≤ l₁)
    (hl₂ : 2 * Real.sqrt ((J * B * Jᴴ).trace.re) *
      Real.sqrt (tracePair (J * B * Jᴴ) (1 - Q)) ≤ l₂)
    (hcap₁ : τ ≼ c • compress P (J * A * Jᴴ))
    (hcap₂ : υ ≼ c • compress Q (J * B * Jᴴ)) :
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    tracePair (CFC.sqrt τ) (CFC.sqrt υ) ≤ 2 * Real.sqrt M * Real.sqrt (c * (ε + (l₁ + l₂))) := by
  let G := J * F * Jᴴ
  have hG : IsEffect G := lifted_effect J hJ hF
  have ht := caps_test_error hc (hA.mul_mul_conjTranspose_same J) (hB.mul_mul_conjTranspose_same J)
    hP hQ hPP hQQ hG hcap₁ hcap₂
  rw [(lifted_effect_trace J hJ A F).2, (lifted_effect_trace J hJ B F).1] at ht
  exact overlap_le_of_total_error hτ hυ hG hMτ hMυ
    (ht.trans (mul_le_mul_of_nonneg_left (add_le_add herr (add_le_add hl₁ hl₂)) hc))

/-- Exact finite trace budget for the common enlargement, using the observed
weighted leakage and the lower bound on the bin probabilities. -/
theorem commonReference_trace_budget {m I : Type*} [Fintype m] [DecidableEq m] [Fintype I]
    (ρ : Mat m) (P B : I → Mat m) (p : I → ℝ)
    {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀) (hp : ∀ i, p₀ ≤ p i)
    (hB : ∀ i, (B i).PosSemidef) (hP : ∀ i, (P i).IsHermitian)
    (hPP : ∀ i, P i * P i = P i) :
    (commonReference γ ρ P B).trace.re ≤
      (1 + γ) * ρ.trace.re + (1 + γ⁻¹) * ((∑ i, p i * tracePair (B i) (1 - P i)) / p₀) := by
  have hsum : (∑ i, leakage (P i) (B i)).trace.re = ∑ i, (leakage (P i) (B i)).trace.re := by
    rw [Matrix.trace_sum]
    exact map_sum Complex.reAddGroupHom _ _
  simp only [commonReference, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, hsum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (leakage_sum_le_of_cutoff B P p hp₀ hp hB hP hPP)
    (add_nonneg zero_le_one (inv_nonneg.mpr hγ.le)))

/-- The caps construction with source-dependent retained events and the common
ancilla embedding. The input projection family can be taken from the actual
sector dilation above. -/
theorem retained_dilated_caps {m I : Type*} [Fintype m] [DecidableEq m] [Fintype I]
    {L : I → Type*} [∀ i, Fintype (L i)] (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) [IsFiniteMeasure μ] (W : I → Set (Signal d × Signal d))
    (hW : ∀ i, MeasurableSet (W i)) (T : ∀ i, L i → Set (Signal d))
    (J : Matrix m (Fin n) ℂ) (P : I → Mat m) (hP : ∀ i, (P i).IsHermitian)
    {γ p₀ : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p₀) (hp : ∀ i j, p₀ ≤ μ.real (T i j)) :
    let ρ := J * p.rho * Jᴴ
    let B i j := J * retainedConditionalBin p μ (W i) (T i j) * Jᴴ
    ∃ (ρ' : Mat m) (hρ' : ρ'.PosSemidef),
      ρ' = commonReference γ ρ (fun k : Sigma L => P k.1) (fun k => B k.1 k.2) ∧
      ρ ≼ ρ' ∧ (∀ i j, compress (P i) (B i j) ≼ ρ') ∧
      ∃ τ : I → Mat m, ∀ i,
        (τ i).PosSemidef ∧ SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin) ∧
        τ i ≼ shorted ρ' hρ' (LinearMap.range (P i).toEuclideanLin) ∧
        τ i ≼ (γ * p₀)⁻¹ • weightedRows (fun j => μ.real (T i j))
          (fun j => compress (P i) (B i j)) ∧
        ∀ j, compress (P i) (B i j) ≼ (1 + γ) • τ i := by
  have hB i j := retainedConditionalBin_bounds p μ (hW i) (hp₀.trans_le (hp i j))
  refine common_projected_caps _ (p.rho_positive.mul_mul_conjTranspose_same J) P
    (fun i j => J * retainedConditionalBin p μ (W i) (T i j) * Jᴴ) (fun i j => μ.real (T i j))
    hγ hp₀ hP (fun i j => (hB i j).1.mul_mul_conjTranspose_same J) ?_ hp
  intro i j
  have hd : (p.rho - retainedConditionalBin p μ (W i) (T i j)).PosSemidef := (hB i j).2
  simpa only [Loewner, Matrix.mul_sub, Matrix.sub_mul] using hd.mul_mul_conjTranspose_same J

#print axioms strategy_sector_dilation
#print axioms dilated_leakage_eq_wrong
#print axioms lifted_effect_trace
#print axioms conditioned_strategy_caps
#print axioms midpoint_errors_binStates
#print axioms lifted_midpoint_overlap
#print axioms commonReference_trace_budget
#print axioms retained_dilated_caps

end Journal.Testing
