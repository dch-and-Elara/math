import Testing.Allocation
import Testing.Gentle
import KernelBound.Steering

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n I : Type*} [Fintype n] [DecidableEq n]

private theorem sqrt_fixed_right {A P : Mat n} (hA : A.PosSemidef)
    (hP : P.IsHermitian) (hAP : A * P = A) :
    CFC.sqrt A * P = CFC.sqrt A := by
  let S := CFC.sqrt A
  have hS : Sᴴ = S := (sqrt_isHermitian A).eq
  have hSS : S * S = A := sqrt_mul_self hA
  have hz : (S * (1 - P))ᴴ * (S * (1 - P)) = 0 := by
    rw [Matrix.conjTranspose_mul, (isHermitian_one.sub hP).eq, hS]
    have he : (1 - P) * S * (S * (1 - P)) = (1 - P) * (S * S) * (1 - P) := by
      simp only [mul_assoc]
    rw [he, hSS, mul_assoc, Matrix.mul_sub, mul_one, hAP, sub_self, mul_zero]
  have hz' := Matrix.conjTranspose_mul_self_eq_zero.mp hz
  rw [Matrix.mul_sub, mul_one, sub_eq_zero] at hz'
  exact hz'.symm

/-- Different cells of one sector contribute zero Gram entry. -/
theorem overlap_eq_zero_of_orthogonal_projections {A B P Q : Mat n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0)
    (hSA : SupportedOn A (LinearMap.range P.toEuclideanLin))
    (hSB : SupportedOn B (LinearMap.range Q.toEuclideanLin)) :
    tracePair (CFC.sqrt A) (CFC.sqrt B) = 0 := by
  have hAP := (projection_fixed_both hP hPP hA.isHermitian hSA).2
  have hBQ := (projection_fixed_both hQ hQQ hB.isHermitian hSB).2
  have h₁ := sqrt_fixed_right hA hP hAP
  have h₂ : Q * CFC.sqrt B = CFC.sqrt B := by
    simpa only [Matrix.conjTranspose_mul, (sqrt_isHermitian B).eq, hQ.eq] using
      congrArg Matrix.conjTranspose (sqrt_fixed_right hB hQ hBQ)
  have hz : CFC.sqrt A * CFC.sqrt B = 0 := by
    calc
      _ = (CFC.sqrt A * P) * (Q * CFC.sqrt B) := by rw [h₁, h₂]
      _ = CFC.sqrt A * (P * Q) * CFC.sqrt B := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero, zero_mul]
  simp [tracePair, hz]

/-- The caps inequalities transfer errors of a binary test from the unprojected
states to the two steering operators. -/
theorem caps_test_error {A B P Q τ υ F : Mat n} {c : ℝ} (hc : 0 ≤ c)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hF : IsEffect F)
    (hτ : τ ≼ c • compress P A) (hυ : υ ≼ c • compress Q B) :
    tracePair τ (1 - F) + tracePair υ F ≤
      c * (tracePair A (1 - F) + tracePair B F +
        (2 * Real.sqrt A.trace.re * Real.sqrt (tracePair A (1 - P)) +
          2 * Real.sqrt B.trace.re * Real.sqrt (tracePair B (1 - Q)))) := by
  have hp := gentle_effect hA hP hPP (effect_complement hF)
  have hq := gentle_effect hB hQ hQQ hF
  have hpa := (neg_le_abs (tracePair A (1 - F) - tracePair (compress P A) (1 - F))).trans hp
  have hqb := (neg_le_abs (tracePair B F - tracePair (compress Q B) F)).trans hq
  have htrace := add_le_add (tracePair_mono_left hτ hF.2) (tracePair_mono_left hυ hF.1)
  simp only [tracePair_smul_left, ← mul_add] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left (by linarith only [hpa, hqb]) hc)

/-- Conflicting ordered pairs are bounded by test-error certificates.
The same-sector term is zero. The input test can vary by pair. -/
theorem conflictMass_le_tests [Fintype I] {S : Type*} (sector : I → S)
    (conflict : I → I → Prop) (τ P : I → Mat n) {M ε : ℝ}
    (hτ : ∀ i, (τ i).PosSemidef) (hM : ∀ i, (τ i).trace.re ≤ M)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (hS : ∀ i, SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin))
    (horth : ∀ i j, i ≠ j → sector i = sector j → P i * P j = 0)
    (hTest : ∀ i j, i ≠ j → conflict i j → sector i ≠ sector j →
      ∃ F : Mat n, IsEffect F ∧ tracePair (τ i) (1 - F) + tracePair (τ j) F ≤ ε) :
    conflictMass conflict (steeringGram τ) ≤
      (Fintype.card I : ℝ) ^ 2 * (2 * Real.sqrt M * Real.sqrt ε) := by
  classical
  have hc : 0 ≤ 2 * Real.sqrt M * Real.sqrt ε := by positivity
  unfold conflictMass
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, 2 * Real.sqrt M * Real.sqrt ε := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      next hij =>
        change tracePair (CFC.sqrt (τ i)) (CFC.sqrt (τ j)) ≤ _
        by_cases hs : sector i = sector j
        · rw [overlap_eq_zero_of_orthogonal_projections (hτ i) (hτ j) (hP i) (hP j)
            (hPP i) (hPP j) (horth i j hij.1 hs) (hS i) (hS j)]
          exact hc
        · obtain ⟨F, hF, herr⟩ := hTest i j hij.1 hij.2 hs
          exact overlap_le_of_total_error (hτ i) (hτ j) hF (hM i) (hM j) herr
      next => exact hc
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The test estimates are sufficient for the finite steering-mass conclusion:
the cap-kernel comparison only sees the total conflicting overlap. -/
theorem steeringMass_le_of_tests [Fintype I] {S : Type*} (sector : I → S)
    (L : Matrix I I ℝ) (conflict : I → I → Prop) {F Δ ε : ℝ}
    (hcenter : (Matrix.of fun i j => L i j - F ^ 2).PosSemidef)
    (hdiag : ∀ i, L i i = F) (hcap : ∀ i j, L i j ≤ F)
    (hsep : ∀ i j, i ≠ j → ¬conflict i j → L i j ≤ Δ)
    (hf₀ : 0 < F ^ 2 - Δ) (hf₁ : 0 ≤ F - Δ)
    (ρ : Mat n) (τ P : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≼ ρ)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (hsupport : ∀ i, SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin))
    (horth : ∀ i j, i ≠ j → sector i = sector j → P i * P j = 0)
    (hTest : ∀ i j, i ≠ j → conflict i j → sector i ≠ sector j →
      ∃ G : Mat n, IsEffect G ∧ tracePair (τ i) (1 - G) + tracePair (τ j) G ≤ ε) :
    let U := (F - Δ) / (F ^ 2 - Δ)
    steeringMass τ ≤ ρ.trace.re * U +
      Real.sqrt (ρ.trace.re * U *
        ((Fintype.card I : ℝ) ^ 2 * (2 * Real.sqrt ρ.trace.re * Real.sqrt ε))) := by
  have hM (i : I) : (τ i).trace.re ≤ ρ.trace.re := by
    simpa only [tracePair, mul_one] using
      tracePair_mono_left (hdom i) (Matrix.PosSemidef.one : (1 : Mat n).PosSemidef)
  have hg := conflictMass_le_tests sector conflict τ P hτ hM hP hPP hsupport horth hTest
  refine (finite_steering_bound L conflict hcenter hdiag hcap hsep hf₀ hf₁ ρ τ hρ hτ
    (fun i => Matrix.le_iff.mpr (hdom i))).trans ?_
  exact add_le_add le_rfl
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg
      (mul_nonneg (Complex.nonneg_iff.mp hρ.trace_nonneg).1 (div_nonneg hf₁ hf₀.le))))

/-- The strict positive power left after summing over the ordered conflict
pairs at the rates in §7.1 and §7.3. -/
theorem conflict_exponent_pos (d : ℕ) {ζ β : ℝ} (hζ : 0 < ζ)
    (hβ : 1000 * ((d : ℝ) + 1) * ζ < β) :
    0 < β / 4 - ζ - 10 * ((d : ℝ) + 1) * ζ - 2 * (d : ℝ) * ζ := by
  have hd : 0 ≤ (d : ℝ) * ζ := mul_nonneg (Nat.cast_nonneg d) hζ.le
  nlinarith only [hd, hζ, hβ]

#print axioms overlap_eq_zero_of_orthogonal_projections
#print axioms caps_test_error
#print axioms conflictMass_le_tests
#print axioms steeringMass_le_of_tests

end Journal.Testing
