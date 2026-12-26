import Testing.Allocation

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder

variable {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J]

/-- Second moment of a real-valued finite readout of a POVM. -/
noncomputable def secondMoment (a : J → ℝ) (E : J → Mat n) : Mat n :=
  ∑ j, a j ^ 2 • E j

private theorem moment_variance_identity (a : J → ℝ) (E : J → Mat n) (hsum : ∑ j, E j = 1) :
    (∑ j, (a j • 1 - directional a E) * E j * (a j • 1 - directional a E)) =
      secondMoment a E - directional a E * directional a E := by
  let M := directional a E
  have expand (j : J) :
      (a j • 1 - M) * E j * (a j • 1 - M) =
        a j ^ 2 • E j - (a j • E j) * M - M * (a j • E j) + M * E j * M := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_sub, smul_smul, pow_two]
    abel
  change (∑ j, (a j • 1 - M) * E j * (a j • 1 - M)) = _
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum]
  change secondMoment a E - M * M - M * M + M * 1 * M = secondMoment a E - M * M
  rw [mul_one, sub_add_cancel]

/-- A finite POVM's second moment dominates the square of its first moment. -/
theorem first_square_le_secondMoment (a : J → ℝ) (E : J → Mat n)
    (hE : ∀ j, (E j).PosSemidef) (hsum : ∑ j, E j = 1) :
    directional a E * directional a E ≼ secondMoment a E := by
  change (secondMoment a E - directional a E * directional a E).PosSemidef
  rw [← moment_variance_identity a E hsum]
  refine Matrix.posSemidef_sum Finset.univ fun j _ => ?_
  let K : Mat n := a j • 1 - directional a E
  have hK : K.IsHermitian := by
    apply Matrix.IsHermitian.sub _ (directional_hermitian a E (fun k => (hE k).isHermitian))
    change ((a j : ℝ) • (1 : Mat n))ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  simpa only [hK.eq] using (hE j).conjTranspose_mul_mul_same K

omit [Fintype n] in
theorem directional_sub_const (a : J → ℝ) (E : J → Mat n) (H : ℝ) (hsum : ∑ j, E j = 1) :
    directional (fun j => a j - H) E = directional a E - H • 1 := by
  simp only [directional, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum]

theorem trace_compressed_square_le {A P F : Mat n} (hA : A.PosSemidef) (hP : P.IsHermitian)
    (hPP : P * P = P) (hF : F.IsHermitian)
    (hS : SupportedOn A (LinearMap.range P.toEuclideanLin)) :
    tracePair A (compress P F * compress P F) ≤ tracePair A (F * F) := by
  refine (trace_allocate_one ({()} : Finset Unit) (fun _ => P) (fun _ => A) A F hA hF
    (fun _ _ => hP) (fun _ _ => hPP) (fun i _ j _ h => (h (Subsingleton.elim i j)).elim)
    (fun _ _ => hA) (fun _ _ => loewner_refl A) (fun _ _ => hS)).trans' ?_
  simp

/-- Rare tracking allocation at one observation. For a supported state the
first moment compresses to Z, and centering by the signal height compresses to
Z − H P. Its square is paid for by the original POVM's squared-error readout. -/
theorem allocate_rare (a : J → ℝ) (E : J → Mat n) (H : ℝ) {A P : Mat n}
    (hE : ∀ j, (E j).PosSemidef) (hsum : ∑ j, E j = 1) (hA : A.PosSemidef)
    (hP : P.IsHermitian) (hPP : P * P = P)
    (hS : SupportedOn A (LinearMap.range P.toEuclideanLin)) :
    let Z := compress P (directional a E)
    tracePair A ((Z - H • P) * (Z - H • P)) ≤
      ∑ j, (a j - H) ^ 2 * tracePair A (E j) := by
  let f := fun j => a j - H
  have hc : compress P (directional f E) = compress P (directional a E) - H • P := by
    rw [directional_sub_const a E H hsum]
    simp only [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hPP]
  have hz := trace_compressed_square_le hA hP hPP
    (directional_hermitian f E (fun j => (hE j).isHermitian)) hS
  rw [hc] at hz
  have hsecond := tracePair_mono_right hA (first_square_le_secondMoment f E hE hsum)
  simp only [secondMoment, tracePair_sum_right, tracePair_smul_right] at hsecond
  exact hz.trans hsecond

#print axioms first_square_le_secondMoment
#print axioms allocate_rare

end Journal.Testing
