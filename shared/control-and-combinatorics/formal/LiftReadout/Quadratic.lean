import QuantumCaps.Dilation

namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.QuantumCaps
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {m : Type} [Fintype m] [DecidableEq m] {n : ℕ}
set_option maxHeartbeats 700000

def squareError (X : Mat m) (H : ℝ) : Mat m := (X-H • 1)*(X-H • 1)

theorem squareError_psd {X : Mat m} (hX : X.IsHermitian) (H : ℝ) :
    (squareError X H).PosSemidef := by
  have hs : (X-H • (1 : Mat m)).IsHermitian := by
    simp only [IsHermitian, Matrix.conjTranspose_sub, hX.eq, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one]
  simpa only [squareError,hs.eq] using Matrix.posSemidef_conjTranspose_mul_self (X-H • (1 : Mat m))

private theorem diff_eq {G : Type} [AddCommGroup G] (a b c d : G) :
    a-(b-c) = a-(b-d)+(c-d) := by abel

theorem square_expand (X : Mat m) (H : ℝ) :
    squareError X H = (X*X-H • X) - (H • X-H^2 • (1 : Mat m)) := by
  rw [squareError,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one, Matrix.mul_smul,Matrix.mul_one,smul_smul,pow_two]

theorem lifted_sq (V : Matrix m (Fin n) ℂ) (hV : Vᴴ * V = 1) (X : QuantumMatrix n) (H : ℝ) :
    squareError (liftState V X) H = liftState V (squareError X H) + H^2 • (1 - V*Vᴴ) := by
  have hh : liftState V X * liftState V X = liftState V (X*X) := by
    unfold liftState
    rw [Matrix.mul_assoc (V * X) Vᴴ,← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,hV,one_mul]
    simp only [Matrix.mul_assoc]
  rw [square_expand,hh,square_expand,smul_sub]
  simp only [liftState, Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  exact diff_eq _ _ _ _

theorem lifted_le {V : Matrix m (Fin n) ℂ} (hV : Vᴴ * V = 1)
    {X : QuantumMatrix n} {H C : ℝ} (hC : H^2 ≤ C) (hX : squareError X H ≼ C • 1) :
    squareError (liftState V X) H ≼ C • 1 := by
  have hE : (1-V*Vᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using (lifted_effect V hV (show IsEffect (1 : QuantumMatrix n) from
      ⟨Matrix.PosSemidef.one, by rw [sub_self];exact Matrix.PosSemidef.zero⟩)).2
  have hm := liftState_dom V hX
  have hr := hE.smul (sub_nonneg.mpr hC)
  rw [lifted_sq V hV]
  unfold Loewner liftState at hm ⊢
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hm
  convert hm.add hr using 1
  simp only [sub_smul,smul_sub]
  abel

theorem trace_lifted_sq {V : Matrix m (Fin n) ℂ} (hV : Vᴴ * V = 1)
    (B X : QuantumMatrix n) (H : ℝ) :
    tracePair (liftState V B) (squareError (liftState V X) H) = tracePair B (squareError X H) := by
  rw [lifted_sq V hV, tracePair_add_right,tracePair_smul_right]
  unfold liftState
  rw [(lifted_effect_trace V hV _ _).1]
  have h : Vᴴ * (1-V*Vᴴ) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hV,Matrix.one_mul,sub_self]
  rw [tracePair_dilation,h,Matrix.zero_mul]
  simp [tracePair]

theorem trace_compressed_sq {A P F : Mat m} (hA : A.PosSemidef) (hP : P.IsHermitian)
    (hPP : P*P=P) (hF : F.IsHermitian) (H : ℝ) :
    tracePair (compress P A) (squareError (compress P F) H) ≤
      tracePair (compress P A) (squareError F H) := by
  have hh : (F - H • (1 : Mat m)).IsHermitian := by
    simp only [IsHermitian, Matrix.conjTranspose_sub,hF.eq,Matrix.conjTranspose_smul,
      star_trivial,Matrix.conjTranspose_one]
  have hh' := trace_compressed_square_le (compress_posSemidef hP hA) hP hPP hh (compress_supported P A)
  refine le_trans (le_of_eq ?_) hh'
  have h₁ : compress P (F - H • 1) = compress P F - H • P := by
    simp only [compress,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hPP]
  have h₂ : compress P A * P = compress P A := by
    rw [compress, Matrix.mul_assoc (P*A),hPP]
  have h₃ : compress P F * P = compress P F := by
    rw [compress, Matrix.mul_assoc (P*F),hPP]
  rw [h₁,tracePair,tracePair,squareError]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, hPP,h₃,h₂]
  simp only [compress, ← Matrix.mul_assoc, hPP]

#print axioms trace_compressed_sq
end
end Journal.LiftReadout
