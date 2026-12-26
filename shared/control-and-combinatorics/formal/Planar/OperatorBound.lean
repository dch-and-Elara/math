import KernelBound.Steering
import Mathlib.Tactic.Ring

namespace Journal.Planar

open Matrix Journal.KernelBound
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I]

local notation "M" => Matrix n n ℂ

private theorem tracePair_mono {T A B : M} (ht : T.PosSemidef) (h : A ≤ B) :
    tracePair T A ≤ tracePair T B := by
  have hp := tracePair_nonneg ht (Matrix.le_iff.mp h)
  simp only [tracePair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hp ⊢
  exact sub_nonneg.mp hp

omit [DecidableEq n] in
private theorem tracePair_compress {T P A : M} (hleft : P * T = T) (hright : T * P = T) :
    tracePair T (P * A * P) = tracePair T A := by
  rw [tracePair, ← Matrix.mul_assoc T, ← Matrix.mul_assoc T, hright,
    Matrix.trace_mul_comm (T * A) P, ← Matrix.mul_assoc, hleft]
  rfl

omit [DecidableEq n] in
private theorem tracePair_compress_left {T P A : M} (h : T * P = T) :
    tracePair T (P * A) = tracePair T A := by
  rw [tracePair, ← Matrix.mul_assoc, h]
  rfl

omit [DecidableEq n] in
private theorem traceReal_cyclic (X Y : M) :
    (X * Y).trace.re = (Y * X).trace.re :=
  congrArg Complex.re (Matrix.trace_mul_comm X Y)

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem traceReal_gram (X : M) : (Xᴴ * X).trace.re = ‖X‖ ^ 2 := by
  rw [traceReal_cyclic]
  have h : (Complex.ofReal ‖X‖) ^ 2 = (X * Xᴴ).trace :=
    Matrix.frobenius_norm_sq_eq_trace X
  rw [← Complex.ofReal_pow] at h
  simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm

private theorem traceReal_cauchy (X Y : M) :
    (Xᴴ * Y).trace.re ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have h := (Complex.abs_re_le_norm (Xᴴ * Y).trace).trans
    (Matrix.norm_trace_mul_le_frobenius_norm Xᴴ Y)
  rw [Matrix.frobenius_norm_conjTranspose] at h
  rw [traceReal_gram, traceReal_gram, ← mul_pow, ← sq_abs ((Xᴴ * Y).trace.re)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end Frobenius

private theorem trace_sqrt_congr {T : M} (ht : T.PosSemidef) (A : M) :
    (CFC.sqrt T * A * CFC.sqrt T).trace.re = tracePair T A := by
  rw [traceReal_cyclic, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ ht.nonneg]
  rfl

/-- Scalar combination of the three Hilbert–Schmidt Cauchy–Schwarz inequalities. -/
private theorem trace_mass_algebra {m b v w q c : ℝ}
    (hm : 0 ≤ m) (hw : 0 ≤ w)
    (h₁ : b ^ 2 ≤ m * q) (h₂ : m ^ 2 ≤ b * v) (h₃ : v ^ 2 ≤ m * w)
    (hq : q ≤ c * m) (hc : 0 ≤ c) : m ≤ c * w := by
  rcases hm.eq_or_lt with rfl | hm'
  · exact mul_nonneg hc hw
  have hbb : b ^ 2 ≤ c * m ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hq hm'.le
    nlinarith only [h, h₁]
  have h := calc
    m ^ 4 = (m ^ 2) ^ 2 := by ring
    _ ≤ (b * v) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
    _ = b ^ 2 * v ^ 2 := by ring
    _ ≤ (c * m ^ 2) * (m * w) :=
      mul_le_mul hbb h₃ (sq_nonneg _) (mul_nonneg hc (sq_nonneg _))
    _ = (c * w) * m ^ 3 := by ring
  apply (mul_le_mul_iff_right₀ (pow_pos hm' 3)).mp
  calc
    m ^ 3 * m = m ^ 4 := by ring
    _ ≤ (c * w) * m ^ 3 := h
    _ = m ^ 3 * (c * w) := mul_comm _ _

set_option maxHeartbeats 1500000 in
private theorem local_trace_dual {T P B R : M}
    (ht : T.PosSemidef) (hp : P.IsHermitian) (hpid : P * P = P)
    (hsupport : P * T = T) (hb : B.PosSemidef) (hr : R.PosSemidef) (hbr : B * R = 1)
    {c : ℝ} (hc : 0 ≤ c) (hloc : P * (B * B) * P ≤ c • P) :
    T.trace.re ≤ c * tracePair T (R * P * R) := by
  let A := CFC.sqrt T
  let D := CFC.sqrt B
  have ha : Aᴴ = A := (CFC.sqrt_nonneg T).posSemidef.isHermitian.eq
  have hd : Dᴴ = D := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hbb : D * D = B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  have haa : Aᴴ * A = T := by rw [ha, CFC.sqrt_mul_sqrt_self T ht.nonneg]
  have hcongr (Z : M) : (A * Z * A).trace.re = tracePair T Z := trace_sqrt_congr ht Z
  have htr : T * P = T := by
    have h := congrArg Matrix.conjTranspose hsupport
    simpa only [Matrix.conjTranspose_mul, hp.eq, ht.isHermitian.eq] using h
  have hP : P.PosSemidef := by
    simpa only [hp.eq, hpid] using Matrix.posSemidef_conjTranspose_mul_self P
  have hpp : (R * P * R).PosSemidef := by
    simpa only [hr.isHermitian.eq] using hP.conjTranspose_mul_mul_same R
  have hloc' := tracePair_mono ht hloc
  rw [tracePair_compress hsupport htr, tracePair_smul_right,
    show tracePair T P = T.trace.re by simp [tracePair, htr]] at hloc'
  have h₁ := traceReal_cauchy A (B * A)
  have h₁' : tracePair T B ^ 2 ≤ T.trace.re * tracePair T (B * B) := by
    have hl : Aᴴ * (B * A) = A * B * A := by rw [ha, Matrix.mul_assoc]
    have hr : (B * A)ᴴ * (B * A) = A * (B * B) * A := by
      simp only [Matrix.conjTranspose_mul, ha, hb.isHermitian.eq, Matrix.mul_assoc]
    simpa only [hl, hr, haa, hcongr] using h₁
  have h₂ := traceReal_cauchy (D * A) (D * (R * A))
  have h₂' : T.trace.re ^ 2 ≤ tracePair T B * tracePair T R := by
    have hmain : (D * A)ᴴ * (D * (R * A)) = T := by
      rw [Matrix.conjTranspose_mul, hd, ha, Matrix.mul_assoc, ← Matrix.mul_assoc D D,
        hbb, ← Matrix.mul_assoc B R, hbr, Matrix.one_mul]
      exact CFC.sqrt_mul_sqrt_self T ht.nonneg
    have hleft : (D * A)ᴴ * (D * A) = A * B * A := by
      rw [Matrix.conjTranspose_mul, hd, ha, Matrix.mul_assoc, ← Matrix.mul_assoc D D, hbb,
        ← Matrix.mul_assoc]
    have hright : (D * (R * A))ᴴ * (D * (R * A)) = A * R * A := by
      simp only [Matrix.conjTranspose_mul, hd, ha, hr.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D D, hbb, ← Matrix.mul_assoc B R, hbr, Matrix.one_mul,
        ← Matrix.mul_assoc]
    simpa only [hmain, hleft, hright, hcongr] using h₂
  have h₃ := traceReal_cauchy A (P * (R * A))
  have h₃' : tracePair T R ^ 2 ≤ T.trace.re * tracePair T (R * P * R) := by
    have hleft : (Aᴴ * (P * (R * A))).trace.re = tracePair T R := by
      rw [ha, ← Matrix.mul_assoc P R, ← Matrix.mul_assoc A, trace_sqrt_congr ht,
        tracePair_compress_left htr]
    have hright : (P * (R * A))ᴴ * (P * (R * A)) = A * (R * P * R) * A := by
      simp only [Matrix.conjTranspose_mul, hp.eq, ha, hr.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hpid]
    simpa only [hleft, hright, hcongr, haa] using h₃
  exact trace_mass_algebra (Complex.nonneg_iff.mp ht.trace_nonneg).1
    (tracePair_nonneg ht hpp)
    h₁' h₂' h₃' hloc' hc

omit [DecidableEq n] in
private theorem projection_psd {P : M} (h : P.IsHermitian) (hp : P * P = P) :
    P.PosSemidef := by simpa only [h.eq, hp] using Matrix.posSemidef_conjTranspose_mul_self P

set_option maxHeartbeats 2000000 in
/-- The exact operator bound from a local compression bound on the sum of
projections. Regularizing the sum avoids any invertibility hypothesis. -/
theorem exact_mass_of_local_projections (ρ : M) (τ P : I → M) {r : ℝ}
    (hr : 0 ≤ r) (hρ : ρ.PosSemidef) (hτ : ∀ i, (τ i).PosSemidef)
    (hdom : ∀ i, τ i ≤ ρ) (hP : ∀ i, (P i).IsHermitian)
    (hPid : ∀ i, P i * P i = P i) (hsup : ∀ i, P i * τ i = τ i)
    (hlocal : ∀ i, P i * (∑ j, P j) * P i ≤ r • P i) :
    steeringMass τ ≤ r * ρ.trace.re := by
  let S := ∑ i, P i
  have hs : S.PosSemidef := Matrix.posSemidef_sum _ (fun i _ => projection_psd (hP i) (hPid i))
  have hε (ε : ℝ) (hε : 0 < ε) : steeringMass τ ≤ (r + ε) * ρ.trace.re := by
    let T := S + ε • (1 : M)
    have hT : T.PosDef := Matrix.PosDef.posSemidef_add hs (Matrix.PosDef.one.smul hε)
    let B := CFC.sqrt T
    let R := B⁻¹
    have hB : B.PosSemidef := (CFC.sqrt_nonneg T).posSemidef
    have hBsq : B * B = T := CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg
    have hDet := (Matrix.isUnit_iff_isUnit_det (A := T)).mp hT.isUnit
    rw [← hBsq, Matrix.det_mul] at hDet
    have hDetB := isUnit_of_mul_isUnit_left hDet
    have hBR : B * R = 1 := Matrix.mul_nonsing_inv _ hDetB
    have hRB : R * B = 1 := Matrix.nonsing_inv_mul _ hDetB
    have hR : R.PosSemidef := hB.inv
    have hRherm : Rᴴ = R := hR.isHermitian.eq
    have hSP : R * S * R ≤ 1 := by
      have hST : S ≤ T := by
        exact le_add_of_nonneg_right ((Matrix.PosSemidef.one.smul hε.le).nonneg)
      apply Matrix.le_iff.mpr
      have hp := (Matrix.le_iff.mp hST).conjTranspose_mul_mul_same R
      rw [hRherm, Matrix.mul_sub, Matrix.sub_mul, ← hBsq, ← Matrix.mul_assoc R B,
        hRB, Matrix.one_mul, hBR] at hp
      exact hp
    have hu (i : I) : (R * P i * R).PosSemidef := by
      simpa only [hRherm] using (projection_psd (hP i) (hPid i)).conjTranspose_mul_mul_same R
    have hl (i : I) : P i * (B * B) * P i ≤ (r + ε) • P i := by
      rw [hBsq, show T = S + ε • (1 : M) from rfl, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPid, add_smul]
      exact add_le_add (hlocal i) le_rfl
    calc
      steeringMass τ ≤ ∑ i, (r + ε) * tracePair (τ i) (R * P i * R) :=
        Finset.sum_le_sum (fun i _ => local_trace_dual (hτ i) (hP i) (hPid i) (hsup i) hB hR hBR
          (add_nonneg hr hε.le) (hl i))
      _ ≤ ∑ i, (r + ε) * tracePair ρ (R * P i * R) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (by simpa only [tracePair_comm _ (R * P i * R)] using tracePair_mono (hu i) (hdom i))
          (add_nonneg hr hε.le))
      _ = (r + ε) * tracePair ρ (R * S * R) := by
        simp only [S, Matrix.sum_mul, tracePair_sum_right, Finset.mul_sum]
      _ ≤ (r + ε) * ρ.trace.re :=
        mul_le_mul_of_nonneg_left (by simpa [tracePair] using tracePair_mono hρ hSP) (add_nonneg hr hε.le)
  have hn : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  by_contra h
  have hgap : 0 < steeringMass τ - r * ρ.trace.re := sub_pos.mpr (lt_of_not_ge h)
  let ε := (steeringMass τ - r * ρ.trace.re) / (ρ.trace.re + 1)
  have hd : 0 < ρ.trace.re + 1 := by linarith
  have hpos : 0 < ε := div_pos hgap hd
  have heq : ε * (ρ.trace.re + 1) = steeringMass τ - r * ρ.trace.re :=
    (div_mul_cancel₀ _ hd.ne')
  have := hε ε hpos
  nlinarith only [this, heq, hpos]

#print axioms Journal.Planar.exact_mass_of_local_projections

end Journal.Planar
