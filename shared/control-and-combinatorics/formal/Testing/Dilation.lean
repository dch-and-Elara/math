import Testing.MatrixTrace
import Mathlib.Tactic.NoncommRing

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n m I : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private noncomputable def isometryOfGram (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    Space n →ₗᵢ[ℂ] Space m where
  toLinearMap := V.toEuclideanLin
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← quad_gram, hV]
    simp only [quad, Matrix.toLpLin_one, LinearMap.id_apply]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem align_isometries (V J : Matrix m n ℂ) (hV : Vᴴ * V = 1) (hJ : Jᴴ * J = 1) :
    ∃ U : Mat m, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * J = V := by
  let v := isometryOfGram V hV
  let j := isometryOfGram J hJ
  let f := v.comp j.equivRange.symm.toLinearIsometry
  let L := f.extend
  let U : Mat m := Matrix.toEuclideanLin.symm L.toLinearMap
  have hU : U.toEuclideanLin = L.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hU₁ : Uᴴ * U = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hU,
      Matrix.toLpLin_one]
    exact L.adjoint_comp_self'
  refine ⟨U, hU₁, mul_eq_one_comm.mp hU₁, ?_⟩
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, hU]
  ext1 x
  let b := j.equivRange x
  change L b.val = v x
  rw [show L b.val = f b from f.extend_apply b]
  simp [f, b]

section Ancilla

variable [Fintype I] [DecidableEq I]

/-- Stack the square roots of the effects, with one coordinate block per outcome. -/
noncomputable def stackEffects (E : I → Mat n) : Matrix (I × n) n ℂ :=
  Matrix.of fun a j => CFC.sqrt (E a.1) a.2 j

omit [DecidableEq I] in
theorem stack_gram (E : I → Mat n) (hE : ∀ i, (E i).PosSemidef) :
    (stackEffects E)ᴴ * stackEffects E = ∑ i, E i := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, star (CFC.sqrt (E i) j a) * CFC.sqrt (E i) j b) = E i a b
  have h := congrFun (congrFun (sqrt_mul_self (hE i)) a) b
  rw [Matrix.mul_apply] at h
  simpa only [(sqrt_isHermitian (E i)).apply a _] using h

private def coordinateProjection (i : I) : Mat (I × n) :=
  Matrix.diagonal fun a => if a.1 = i then 1 else 0

omit [Fintype n] [Fintype I] in
private theorem coordinateProjection_hermitian (i : I) :
    (coordinateProjection (n := n) i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  by_cases hab : a = b
  · subst b
    by_cases h : a.1 = i <;> simp [coordinateProjection, h]
  · simp [coordinateProjection, Matrix.diagonal_apply_ne _ hab,
      Matrix.diagonal_apply_ne _ (Ne.symm hab)]

private theorem coordinateProjection_mul (i j : I) :
    coordinateProjection (n := n) i * coordinateProjection j =
      if i = j then coordinateProjection i else 0 := by
  unfold coordinateProjection
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    congr 1
    funext a
    by_cases h : a.1 = i <;> simp [h]
  · rw [ite_eq_right hij, ← Matrix.diagonal_zero]
    congr 1
    funext a
    by_cases h : a.1 = i
    · simp [h, hij]
    · simp [h]

private theorem stack_readout (E : I → Mat n) (hE : ∀ i, (E i).PosSemidef) (i : I) :
    (stackEffects E)ᴴ * coordinateProjection i * stackEffects E = E i := by
  rw [Matrix.mul_assoc]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h (k : I) : (∑ l : n, (stackEffects E)ᴴ a (k, l) *
      (coordinateProjection i * stackEffects E : Matrix (I × n) n ℂ) (k, l) b) =
        if k = i then E i a b else 0 := by
    by_cases hk : k = i
    · subst k
      simp only [coordinateProjection, Matrix.diagonal_mul, ite_true, one_mul,
        Matrix.conjTranspose_apply, stackEffects, Matrix.of_apply]
      have he := congrFun (congrFun (sqrt_mul_self (hE i)) a) b
      rw [Matrix.mul_apply] at he
      simpa only [(sqrt_isHermitian (E i)).apply a _] using he
    · simp [coordinateProjection, Matrix.diagonal_mul, hk]
  simp_rw [h]
  simp

/-- Naimark dilation on the *same* auxiliary space and with the same fixed
embedding for every finite POVM on a common outcome set. Different observations
and sectors may have different orthogonal-projection families. -/
theorem common_naimark {S : Type*} (anchor : I) (E : S → I → Mat n)
    (hE : ∀ s i, (E s i).PosSemidef) (hsum : ∀ s, ∑ i, E s i = 1) :
    ∃ J : Matrix (I × n) n ℂ, Jᴴ * J = 1 ∧
      ∃ P : S → I → Mat (I × n),
        (∀ s i, (P s i).IsHermitian) ∧
        (∀ s i, P s i * P s i = P s i) ∧
        (∀ s i j, i ≠ j → P s i * P s j = 0) ∧
        ∀ s i, Jᴴ * P s i * J = E s i := by
  classical
  let E₀ (i : I) : Mat n := if i = anchor then 1 else 0
  have hE₀ (i : I) : (E₀ i).PosSemidef := by
    by_cases h : i = anchor <;> simp [E₀, h, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  let J := stackEffects E₀
  have hJ : Jᴴ * J = 1 := by rw [stack_gram E₀ hE₀]; simp [E₀]
  have hu (s : S) := align_isometries (stackEffects (E s)) J
    ((stack_gram (E s) (hE s)).trans (hsum s)) hJ
  choose U hU using hu
  let P (s : S) (i : I) := (U s)ᴴ * coordinateProjection i * U s
  refine ⟨J, hJ, P, ?_, ?_, ?_, ?_⟩
  · exact fun s i => Matrix.isHermitian_conjTranspose_mul_mul _ (coordinateProjection_hermitian i)
  · intro s i
    change (U s)ᴴ * coordinateProjection i * U s * ((U s)ᴴ * coordinateProjection i * U s) = _
    have h : U s * (U s)ᴴ = 1 := (hU s).2.1
    calc
      _ = (U s)ᴴ * (coordinateProjection i * (U s * (U s)ᴴ) * coordinateProjection i) * U s := by
        noncomm_ring
      _ = P s i := by rw [h, mul_one, coordinateProjection_mul, ite_eq_left rfl]
  · intro s i j hij
    change (U s)ᴴ * coordinateProjection i * U s * ((U s)ᴴ * coordinateProjection j * U s) = 0
    calc
      _ = (U s)ᴴ * (coordinateProjection i * (U s * (U s)ᴴ) * coordinateProjection j) * U s := by
        noncomm_ring
      _ = 0 := by
        rw [(hU s).2.1, mul_one, coordinateProjection_mul, ite_eq_right hij, mul_zero, zero_mul]
  · intro s i
    calc
      _ = (U s * J)ᴴ * coordinateProjection i * (U s * J) := by
        unfold P
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [(hU s).2.2, stack_readout (E s) (hE s)]

end Ancilla

omit [DecidableEq n] [DecidableEq m] in
/-- Isometric extension of the state preserves the Born pairing with an
observable whose compression is the original effect. -/
theorem tracePair_dilation (J : Matrix m n ℂ) (A : Mat n) (P : Mat m) :
    tracePair (J * A * Jᴴ) P = tracePair A (Jᴴ * P * J) := by
  unfold tracePair
  rw [show J * A * Jᴴ * P = J * (A * (Jᴴ * P)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

#print axioms common_naimark
#print axioms tracePair_dilation

end Journal.Testing
