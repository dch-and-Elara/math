import Planar.TestOverlap
import Testing.Conflict

namespace Journal.Planar

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I n S : Type*} [Fintype I] [Fintype n] [DecidableEq n]

private theorem same_sector_test {A B P Q : Mat n}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hA' : SupportedOn A (LinearMap.range P.toEuclideanLin))
    (hB' : SupportedOn B (LinearMap.range Q.toEuclideanLin))
    (hQP : Q * P = 0) :
    Testing.IsEffect P ∧ tracePair A (1 - P) + tracePair B P = 0 := by
  have hAP := (Testing.projection_fixed_both hP hPP hA.isHermitian hA').2
  have hBQ := (Testing.projection_fixed_both hQ hQQ hB.isHermitian hB').2
  have hBP : B * P = 0 := by
    calc
      _ = (B * Q) * P := by rw [hBQ]
      _ = _ := by rw [Matrix.mul_assoc, hQP, Matrix.mul_zero]
  refine ⟨Testing.projection_effect hP hPP, ?_⟩
  simp [tracePair, Matrix.mul_sub, hAP, hBP]

/-- From the §7 sector and midpoint tests to the ordered trace-norm error
needed for the §8 repair. Same-sector conflicts have a perfect test. -/
theorem repairError_le_sector_tests (sector : I → S) (conflict : I → I → Prop)
    (hsym : ∀ i j, conflict i j ↔ conflict j i) (τ P : I → Mat n)
    {M ε s : ℝ} (hM₀ : 0 ≤ M) (hε : 0 ≤ ε) (hs : 0 < s)
    (hτ : ∀ i, (τ i).PosSemidef) (hM : ∀ i, (τ i).trace.re ≤ M)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (hsupport : ∀ i, SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin))
    (horth : ∀ i j, i ≠ j → sector i = sector j → P i * P j = 0)
    (hTest : ∀ i j, i ≠ j → conflict i j → sector i ≠ sector j →
      ∃ F : Mat n, Testing.IsEffect F ∧ tracePair (τ i) (1 - F) + tracePair (τ j) F ≤ ε) :
    2 * repairError conflict τ ≤ (Fintype.card I : ℝ) ^ 2 *
      (s ^ 2 * (2 * M) + (s⁻¹) ^ 2 * ε) := by
  classical
  have hTest' (i j : I) : ∃ F : Mat n, i ≠ j ∧ conflict i j →
      Testing.IsEffect F ∧ tracePair (τ i) (1 - F) + tracePair (τ j) F ≤ ε := by
    by_cases hpair : i ≠ j ∧ conflict i j
    · by_cases hsec : sector i = sector j
      · obtain ⟨he, hz⟩ := same_sector_test (hτ i) (hτ j) (hP i) (hP j) (hPP i) (hPP j)
          (hsupport i) (hsupport j) (horth j i hpair.1.symm hsec.symm)
        exact ⟨P i, fun _ => ⟨he, hz ▸ hε⟩⟩
      · obtain ⟨F, hF, he⟩ := hTest i j hpair.1 hpair.2 hsec
        exact ⟨F, fun _ => ⟨hF, he⟩⟩
    · exact ⟨0, fun h => (hpair h).elim⟩
  choose F hF using hTest'
  have hcases (i j : I) (hne : i ≠ j) (hc : conflict i j) :
      (F i j).PosSemidef ∧ F i j ≤ 1 :=
    ⟨(hF i j ⟨hne, hc⟩).1.1, Matrix.le_iff.mpr (hF i j ⟨hne, hc⟩).1.2⟩
  refine (repairError_le_weighted_tests conflict hsym τ hτ F hcases hs).trans ?_
  let bound := s ^ 2 * (2 * M) + (s⁻¹) ^ 2 * ε
  calc
    _ ≤ ∑ _ : I × I, bound := by
      apply Finset.sum_le_sum
      rintro ⟨i, j⟩ _
      split
      · rename_i h
        exact add_le_add
          (mul_le_mul_of_nonneg_left (by linarith [hM i, hM j]) (sq_nonneg s))
          (mul_le_mul_of_nonneg_left (hF i j h).2 (sq_nonneg _))
      · exact add_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (mul_nonneg (sq_nonneg _) hε)
    _ = _ := by
      simp only [bound, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        nsmul_eq_mul, Nat.cast_mul, pow_two]

#print axioms Journal.Planar.repairError_le_sector_tests

end Journal.Planar
