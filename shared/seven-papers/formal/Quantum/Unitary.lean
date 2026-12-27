import Quantum.Lower

open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder
open Matrix

namespace Quantum

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 800000

/-- The sign of a nonsingular Hermitian perpendicular gives a two-message unitary code. -/
noncomputable def unitary_pair (S : Submodule ℂ (Sq I)) (Δ : Sq I)
    (hHerm : Δ.IsHermitian) (hInv : IsUnit Δ) (hPerp : Δ ∈ perp S) : UnitaryCode S Bool := by
  let eigenvalue := hHerm.eigenvalues
  let W := hHerm.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Sq I) W
  have hn (i : I) : eigenvalue i ≠ 0 := by
    have hd := ((isUnit_iff_isUnit_det Δ).mp hInv).ne_zero
    rw [hHerm.det_eq_prod_eigenvalues] at hd
    intro hz
    exact hd (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eigenvalue, hz] at *))
  let a := fun i => ((|eigenvalue i| : ℝ) : ℂ)
  let s := fun i => if eigenvalue i < 0 then (-1 : ℂ) else 1
  let A := C (diagonal a)
  let U := C (diagonal s)
  let t := ∑ i, |eigenvalue i|
  have ht : 0 < t := Finset.sum_pos (fun i _ => abs_pos.mpr (hn i)) Finset.univ_nonempty
  have hA : A.PosSemidef := by
    have hd : (diagonal a).PosSemidef := PosSemidef.diagonal fun i =>
      (RCLike.ofReal_nonneg (K := ℂ)).mpr (abs_nonneg _)
    simpa only [A, C, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (W : Sq I)
  have htrace : trace A = (t : ℂ) := by
    change trace (C (diagonal a)) = _
    simp only [C, Unitary.conjStarAlgAut_apply]
    rw [trace_mul_comm, ← Matrix.mul_assoc]
    have hw : star (W : Sq I) * W = 1 := Unitary.coe_star_mul_self W
    rw [hw, one_mul, trace_diagonal]
    simp [t, a]
  have hU : Uᴴ = U := by
    change star (C (diagonal s)) = _
    rw [← map_star]
    congr 1
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : eigenvalue i < 0 <;> simp [s, hi]
  have hUU : U * U = 1 := by
    change C (diagonal s) * C (diagonal s) = 1
    rw [← map_mul, ← map_one C, diagonal_mul_diagonal]
    congr 1
    rw [← diagonal_one]
    congr 1
    funext i
    by_cases hi : eigenvalue i < 0 <;> simp [s, hi]
  have hUA : U * A = Δ := by
    change C (diagonal s) * C (diagonal a) = Δ
    rw [← map_mul, diagonal_mul_diagonal]
    conv_rhs => rw [hHerm.spectral_theorem]
    congr 2
    funext i
    by_cases hi : eigenvalue i < 0
    · simp [s, a, hi, abs_of_neg hi, eigenvalue]
    · simp [s, a, hi, abs_of_nonneg (le_of_not_gt hi), eigenvalue]
  have hAU : A * U = Δ := by
    change C (diagonal a) * C (diagonal s) = Δ
    rw [← map_mul, diagonal_mul_diagonal]
    have hcomm : (fun i => a i * s i) = fun i => s i * a i := funext fun _ => mul_comm _ _
    rw [hcomm, ← diagonal_mul_diagonal, map_mul]
    exact hUA
  let ρ : Sq I := ((t⁻¹ : ℝ) : ℂ) • A
  have hρtrace : trace ρ = 1 := by
    rw [show trace ρ = t⁻¹ • trace A from trace_smul _ _, htrace]
    change ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1
    exact_mod_cast (inv_mul_cancel₀ ht.ne')
  refine ⟨ρ, hA.smul ((RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr ht.le)), hρtrace,
    fun m _ => if m then U else 1, ?_, ?_⟩
  · intro m
    cases m <;> simp [hU, hUU]
  · intro m l hml j k
    cases m <;> cases l
    · exact (hml rfl).elim
    · change (1 : Sq I) * ρ * Uᴴ ∈ perp S
      rw [one_mul, hU, show ρ * U = ((t⁻¹ : ℝ) : ℂ) • (A * U) from smul_mul_assoc _ _ _, hAU]
      exact (perp S).smul_mem _ hPerp
    · change U * ρ * (1 : Sq I)ᴴ ∈ perp S
      rw [conjTranspose_one, mul_one,
        show U * ρ = ((t⁻¹ : ℝ) : ℂ) • (U * A) from Matrix.mul_smul _ _ _, hUA]
      exact (perp S).smul_mem _ hPerp
    · exact (hml rfl).elim

variable {d : ℕ} [NeZero d] {ε : ℝ}

noncomputable def contrast (d : ℕ) [NeZero d] (i : Fin d) : ℂ :=
  (if i = 0 then (d : ℂ) else 0) - 1

theorem contrast_sum : ∑ i : Fin d, contrast d i = 0 := by
  simp [contrast, Finset.sum_sub_distrib]

/-- Manuscript 114's one-shot sign witness. -/
noncomputable def near_unitary_pair (hd : 2 ≤ d) (he : ε ≠ 0) :
    UnitaryCode (graphNear d ε) Bool := by
  let P : Sq (Fin d) := columns ε
  let Δ := P * diagonal (contrast d) * Pᴴ
  have hdiag : (diagonal (contrast d)).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [contrast, hi]
  have hinv : IsUnit (diagonal (contrast d)) := by
    apply isUnit_diagonal.mpr
    refine isUnit_iff_exists_inv.mpr ⟨fun i => (contrast d i)⁻¹, ?_⟩
    funext i
    change contrast d i * (contrast d i)⁻¹ = 1
    apply mul_inv_cancel₀
    by_cases hi : i = 0
    · simp [contrast, hi, sub_ne_zero, show (d : ℂ) ≠ 1 by exact_mod_cast (show d ≠ 1 by omega)]
    · simp [contrast, hi]
  have hp : IsUnit P := columns_isUnit he
  have hp' : IsUnit Pᴴ := by
    obtain ⟨Q,hQ⟩ := isUnit_iff_exists_inv.mp hp
    exact isUnit_iff_exists_inv'.mpr ⟨Qᴴ, by simpa using congrArg conjTranspose hQ⟩
  exact unitary_pair (graphNear d ε) Δ
    (isHermitian_mul_mul_conjTranspose P hdiag) ((hp.mul hinv).mul hp')
    ((near_perp_iff he).mpr ⟨contrast d,contrast_sum,rfl⟩)

end Quantum

#print axioms Quantum.near_unitary_pair
