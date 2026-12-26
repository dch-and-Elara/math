import Testing.MatrixTrace
import Mathlib.Tactic.NoncommRing

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder

variable {n I J : Type*} [Fintype n] [DecidableEq n]

theorem projection_fixes_supported {P A : Mat n} (hPP : P * P = P)
    (hA : SupportedOn A (LinearMap.range P.toEuclideanLin)) : P * A = A := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  obtain ⟨y, hy⟩ := hA (show A.toEuclideanLin x ∈ LinearMap.range A.toEuclideanLin from ⟨x, rfl⟩)
  change (P * A).toEuclideanLin x = A.toEuclideanLin x
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, hPP]

theorem projection_fixed_both {P A : Mat n} (hP : P.IsHermitian) (hPP : P * P = P)
    (hA : A.IsHermitian) (hS : SupportedOn A (LinearMap.range P.toEuclideanLin)) :
    P * A = A ∧ A * P = A := by
  have h := projection_fixes_supported hPP hS
  refine ⟨h, ?_⟩
  simpa only [Matrix.conjTranspose_mul, hA.eq, hP.eq] using congrArg Matrix.conjTranspose h

theorem sum_projection_effect (s : Finset I) (P : I → Mat n)
    (hP : ∀ i ∈ s, (P i).IsHermitian) (hPP : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    IsEffect (∑ i ∈ s, P i) := by
  have hpsd := Matrix.posSemidef_sum s (fun i hi => projection_posSemidef (hP i hi) (hPP i hi))
  apply projection_effect hpsd.isHermitian
  simp only [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hji => horth j hj i hi hji) (by simp [hi]), hPP i hi]

omit [DecidableEq n] in
private theorem trace_compress_sq {P A F : Mat n} (hPP : P * P = P)
    (hPA : P * A = A) (hAP : A * P = A) :
    tracePair A (compress P F * compress P F) = tracePair A (F * P * F) := by
  unfold tracePair compress
  have h₁ : A * (P * F * P * (P * F * P)) = (A * P) * F * (P * P) * F * P := by
    noncomm_ring
  rw [h₁, hAP, hPP, Matrix.trace_mul_comm _ P]
  simp only [← mul_assoc, hPA]

theorem trace_allocate_one (s : Finset I) (P R : I → Mat n) (ρ F : Mat n)
    (hρ : ρ.PosSemidef) (hF : F.IsHermitian)
    (hP : ∀ i ∈ s, (P i).IsHermitian) (hPP : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0)
    (hR : ∀ i ∈ s, (R i).PosSemidef) (hdom : ∀ i ∈ s, R i ≼ ρ)
    (hsupport : ∀ i ∈ s, SupportedOn (R i) (LinearMap.range (P i).toEuclideanLin)) :
    (∑ i ∈ s, tracePair (R i) (compress (P i) F * compress (P i) F)) ≤ tracePair ρ (F * F) := by
  have hQ := sum_projection_effect s P hP hPP horth
  calc
    _ = ∑ i ∈ s, tracePair (R i) (F * P i * F) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨h₁, h₂⟩ := projection_fixed_both (hP i hi) (hPP i hi) (hR i hi).isHermitian
        (hsupport i hi)
      exact trace_compress_sq (hPP i hi) h₁ h₂
    _ ≤ ∑ i ∈ s, tracePair ρ (F * P i * F) := by
      exact Finset.sum_le_sum fun i hi => tracePair_mono_left (hdom i hi)
        (by simpa only [hF.eq] using
          (projection_posSemidef (hP i hi) (hPP i hi)).conjTranspose_mul_mul_same F)
    _ = tracePair ρ (F * (∑ i ∈ s, P i) * F) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, tracePair_sum_right]
    _ ≤ _ := by
      apply tracePair_mono_right hρ
      change (F * F - F * (∑ i ∈ s, P i) * F).PosSemidef
      simpa only [hF.eq, Matrix.mul_sub, Matrix.sub_mul, mul_one] using
        hQ.2.conjTranspose_mul_mul_same F

/-- Real directional first moment of a tuple of self-adjoint observables. -/
noncomputable def directional [Fintype J] (a : J → ℝ) (F : J → Mat n) : Mat n :=
  ∑ j, a j • F j

omit [Fintype n] [DecidableEq n] in
theorem directional_hermitian [Fintype J] (a : J → ℝ) (F : J → Mat n)
    (hF : ∀ j, (F j).IsHermitian) : (directional a F).IsHermitian := by
  change (∑ j, a j • F j)ᴴ = ∑ j, a j • F j
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.conjTranspose_smul, star_trivial, (hF j).eq]

omit [DecidableEq n] in
theorem compress_directional [Fintype J] (P : Mat n) (a : J → ℝ) (F : J → Mat n) :
    compress P (directional a F) = directional a (fun j => compress P (F j)) := by
  simp only [compress, directional, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

private theorem quad_self_mul {A : Mat n} (hA : A.IsHermitian) (x : Space n) :
    quad (A * A) x = ‖A.toEuclideanLin x‖ ^ 2 := by
  simpa only [hA.eq] using quad_gram A x

theorem directional_square_le [Fintype J] (a : J → ℝ) (F : J → Mat n)
    (ha : ∑ j, a j ^ 2 = 1) (hF : ∀ j, (F j).IsHermitian) :
    directional a F * directional a F ≼ ∑ j, F j * F j := by
  have hM := directional_hermitian a F hF
  have hsquare {A : Mat n} (hA : A.IsHermitian) : (A * A).PosSemidef := by
    simpa only [hA.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  apply loewner_of_quad_le (hsquare hM).isHermitian
    (Matrix.posSemidef_sum Finset.univ (fun j _ => hsquare (hF j))).isHermitian
  intro x
  rw [quad_self_mul hM, quad_sum]
  simp_rw [quad_self_mul (hF _)]
  have hsum : (directional a F).toEuclideanLin x =
      ∑ j, a j • (F j).toEuclideanLin x := by
    change (∑ j, (a j : ℂ) • F j).toEuclideanLin x = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have hnorm : ‖(directional a F).toEuclideanLin x‖ ≤
      ∑ j, |a j| * ‖(F j).toEuclideanLin x‖ := by
    rw [hsum]
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun j => a j • (F j).toEuclideanLin x)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |a j|)
    (fun j => ‖(F j).toEuclideanLin x‖)
  rw [show (∑ j, |a j| ^ 2) = 1 by simpa only [sq_abs] using ha, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

/-- The two matrix inequalities in the central-cost allocation, at one observation.
The finite set is the set of windows containing the observation. -/
theorem allocate_central [Fintype J] (s : Finset I) (P R τ : I → Mat n)
    (ρ : Mat n) (F : J → Mat n) (e : I → J → ℝ)
    (hρ : ρ.PosSemidef) (hF : ∀ j, (F j).IsHermitian)
    (hP : ∀ i ∈ s, (P i).IsHermitian) (hPP : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0)
    (hR : ∀ i ∈ s, (R i).PosSemidef) (hdom : ∀ i ∈ s, R i ≼ ρ)
    (hsupport : ∀ i ∈ s, SupportedOn (R i) (LinearMap.range (P i).toEuclideanLin))
    (hτ : ∀ i ∈ s, (τ i).PosSemidef) (hτR : ∀ i ∈ s, τ i ≼ R i)
    (he : ∀ i ∈ s, ∑ j, e i j ^ 2 = 1) :
    let Z i := compress (P i) (directional (e i) F)
    let center := ∑ i ∈ s, tracePair (R i) (∑ j, compress (P i) (F j) * compress (P i) (F j))
    (∑ i ∈ s, tracePair (τ i) (Z i * Z i)) ≤ center ∧
      center ≤ tracePair ρ (∑ j, F j * F j) := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    dsimp only
    rw [compress_directional]
    let W := fun j => compress (P i) (F j)
    have hW (j : J) : (W j).IsHermitian := by
      simpa only [W, compress, (hP i hi).eq] using
        Matrix.isHermitian_conjTranspose_mul_mul (P i) (hF j)
    exact (tracePair_mono_right (hτ i hi) (directional_square_le (e i) W (he i hi) hW)).trans
      (tracePair_mono_left (hτR i hi)
        (Matrix.posSemidef_sum Finset.univ (fun j _ => by
          simpa only [(hW j).eq] using Matrix.posSemidef_conjTranspose_mul_self (W j))))
  · simp_rw [tracePair_sum_right]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ =>
      trace_allocate_one s P R ρ (F j) hρ (hF j) hP hPP horth hR hdom hsupport

#print axioms allocate_central

end Journal.Testing
