import Testing.Strategy
import Planar.Audit

namespace Journal.QuantumCaps
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem compression_effect {P A F : Mat n} (hP : P.IsHermitian) (hPP : P*P=P)
    (hA : A.PosSemidef) (hF : IsEffect F) {g : ℝ} (hg : 0 < g) :
    tracePair (compress P A) F ≤
      (1+g) * tracePair A F + (1+g⁻¹) * tracePair A (1-P) := by
  have h := tracePair_mono_left (compress_le_with_leakage hP hA hg) hF.1
  rw [tracePair_add_left,tracePair_smul_left,tracePair_smul_left] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [← trace_leakage hPP]
  exact tracePair_effect_le_trace (leakage_posSemidef hP hA) hF

omit [DecidableEq n] in
theorem compress_weightedRows [Fintype I] (p : I → ℝ) (P : Mat n) (B : I → Mat n) :
    weightedRows p (fun i => compress P (B i)) = compress P (weightedRows p B) := by
  simp only [weightedRows,compress,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem cap_error {P A F τ : Mat n} (hP : P.IsHermitian) (hPP : P*P=P)
    (hA : A.PosSemidef) (hF : IsEffect F) {g q : ℝ} (hg : 0 < g) (hq : 0 < q)
    (ht : τ ≼ (g * (q*g))⁻¹ • compress P A)
    (herr : tracePair A F ≤ q*g^10) (hleak : tracePair A (1-P) ≤ q*g^10) :
    tracePair τ F ≤ 4*g^8 := by
  have h := tracePair_mono_left ht hF.1
  rw [tracePair_smul_left] at h
  refine h.trans ?_
  have hi := compression_effect hP hPP hA hF zero_lt_one
  rw [inv_one] at hi
  calc
    _ ≤ (g*(q*g))⁻¹ * (4 * (q*g^10)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hi,herr,hleak]) (by positivity)
    _ = _ := by field_simp

theorem reference_arithmetic {g q K S : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hq : 0 < q)
    (hK : K*g ≤ 1) (hS : S ≤ K * (q*g^10)) :
    (1+g)*1 + (1+g⁻¹)*(S / (q*g)) ≤ 1+3*g := by
  have hh : S ≤ q*g^9 := by
    calc
      _ ≤ K * (q*g^10) := hS
      _ = (K*g)*(q*g^9) := by ring
      _ ≤ q*g^9 := mul_le_of_le_one_left (by positivity) hK
  have hs : S / (q*g) ≤ g^8 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hh])
  have hf : (1+g⁻¹)*g^8 = g^8 + g^7 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+g⁻¹ by positivity),hf,
    pow_le_of_le_one hg.le hg' (show (8 : ℕ) ≠ 0 by decide),
    pow_le_of_le_one hg.le hg' (show (7 : ℕ) ≠ 0 by decide)]

theorem repair_arithmetic {g K R e : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hK₀ : 0 ≤ K) (hK : K*g ≤ 1) (hR : R ≤ 1 + 3*g)
    (he : 2*e ≤ K^2 * ((g^2)^2 * (2 * 4) + ((g^2)⁻¹)^2 * (8*g^8))) :
    (1+g)*R + (1+g⁻¹)*e ≤ 1+23*g := by
  have hh : e ≤ 8*g^2 := by
    have heq : K^2 * ((g^2)^2 * (2 * 4) + ((g^2)⁻¹)^2 * (8*g^8)) =
        16 * g^2 * (K*g)^2 := by field_simp; ring
    have hk2 : (K*g)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (mul_nonneg hK₀ hg.le) hK 2
    linarith only [he,heq,mul_le_of_le_one_right (show 0 ≤ 16*g^2 by positivity) hk2]
  have h₁ : (1+g⁻¹)*(8*g^2) = 8*g^2+8*g := by field_simp
  have h₂ : g^2 ≤ g := by nlinarith
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hR (show 0 ≤ 1+g by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+g⁻¹ by positivity)]

end
end Journal.QuantumCaps
