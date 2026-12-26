import Testing.ActualMoments
import Testing.Clipping

namespace Journal.Testing

open Matrix Journal.Gaussian Journal.Shorting Journal.KernelBound MeasureTheory
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

variable {I J : Type*}
variable {d₀ n₀ : ℕ}

/-- Central matrix allocation for the original Borel receiver POVM at one
observation. The right side is its coordinate second moment, before integrating
over the observation window. -/
theorem allocate_central_receiver [Fintype J] (p : FiniteQuantumMeasurements d₀ n₀)
    (y : Signal d₀) (s : Finset I) (P R τ : I → QuantumMatrix n₀) (ρ : QuantumMatrix n₀)
    (f : J → Signal d₀ → ℝ) (e : I → J → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j, Measurable (f j)) (hbound : ∀ j v, |f j v| ≤ C)
    (hρ : ρ.PosSemidef) (hP : ∀ i ∈ s, (P i).IsHermitian) (hPP : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0)
    (hR : ∀ i ∈ s, (R i).PosSemidef) (hdom : ∀ i ∈ s, R i ≼ ρ)
    (hsupport : ∀ i ∈ s, SupportedOn (R i) (LinearMap.range (P i).toEuclideanLin))
    (hτ : ∀ i ∈ s, (τ i).PosSemidef) (hτR : ∀ i ∈ s, τ i ≼ R i)
    (he : ∀ i ∈ s, ∑ j, e i j ^ 2 = 1) :
    let F j := operatorMoment (p.bob.outcome y) (f j)
    let Z i := compress (P i) (directional (e i) F)
    (∑ i ∈ s, tracePair (τ i) (Z i * Z i)) ≤
      tracePair ρ (∑ j, operatorMoment (p.bob.outcome y) (fun v => f j v ^ 2)) := by
  let F j := operatorMoment (p.bob.outcome y) (f j)
  have hF (j : J) := receiver_moment_hermitian p y (f j) (hf j) hC (hbound j)
  obtain ⟨ha, hb⟩ := allocate_central s P R τ ρ F e hρ hF hP hPP horth hR hdom hsupport hτ hτR he
  refine (ha.trans hb).trans ?_
  rw [tracePair_sum_right, tracePair_sum_right]
  exact Finset.sum_le_sum fun j _ =>
    tracePair_mono_right hρ (receiver_moment_square_le p y (f j) (hf j) hC (hbound j))

/-- Rare tracking matrix allocation for the original Borel receiver POVM,
including spectral clipping on the cell support. The state is the projected
rare state. -/
theorem allocate_rare_receiver (p : FiniteQuantumMeasurements d₀ n₀)
    (y : Signal d₀) (f : Signal d₀ → ℝ) (H : ℝ) (hH : 0 ≤ H)
    {C : ℝ} (hC : 0 ≤ C) (hf : Measurable f) (hbound : ∀ v, |f v| ≤ C)
    {A P : QuantumMatrix n₀} (hA : A.PosSemidef) (hP : P.IsHermitian)
    (hPP : P * P = P) (hS : SupportedOn A (LinearMap.range P.toEuclideanLin)) :
    let Z := compress P (operatorMoment (p.bob.outcome y) f)
    let V := clipObservable H Z
    tracePair A ((V - H • P) * (V - H • P)) ≤
      tracePair A (operatorMoment (p.bob.outcome y) (fun v => (f v - H) ^ 2)) := by
  let μ := p.bob.outcome y
  let F := operatorMoment μ f
  let Z := compress P F
  have hF : F.IsHermitian := receiver_moment_hermitian p y f hf hC hbound
  have hZ : Z.IsHermitian := by
    simpa only [Z, compress, hP.eq] using Matrix.isHermitian_conjTranspose_mul_mul P hF
  have hPZ : P * Z = Z := by
    simp only [Z, compress, ← mul_assoc, hPP]
  have hclip := (clip_reduces_cell_squares hZ hP hPZ hH).2.2.2
  refine (tracePair_mono_right hA hclip).trans ?_
  let Fc := operatorMoment μ (fun v => f v - H)
  have hFc : Fc = F - H • 1 := operatorMoment_sub_const μ (p.bob_total y) f hf hbound H
  have hcb (v : Signal d₀) : |f v - H| ≤ C + |H| :=
    (abs_sub _ _).trans (add_le_add (hbound v) le_rfl)
  have hCn : 0 ≤ C + |H| := add_nonneg hC (abs_nonneg _)
  have hFcH := receiver_moment_hermitian p y (fun v => f v - H)
    (hf.sub measurable_const) hCn hcb
  have hcompress : compress P Fc = Z - H • P := by
    rw [hFc]
    simp only [compress, Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hPP]
  have hfirst := trace_compressed_square_le hA hP hPP hFcH hS
  rw [show operatorMoment (p.bob.outcome y) (fun v => f v - H) = Fc from rfl, hcompress] at hfirst
  exact hfirst.trans (tracePair_mono_right hA (receiver_moment_square_le p y (fun v => f v - H)
    (hf.sub measurable_const) hCn hcb))

#print axioms allocate_central_receiver
#print axioms allocate_rare_receiver

end Journal.Testing
