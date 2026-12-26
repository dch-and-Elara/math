import LiftReadout.Quadratic
import LiftReadout.Along

namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.QuantumCaps
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {m : Type} [Fintype m] [DecidableEq m] {d n : ℕ}
set_option maxHeartbeats 600000

theorem trace_bounded {A X : Mat m} (ha : A.PosSemidef) {C : ℝ}
    (h : X ≼ C • 1) : tracePair A X ≤ C * A.trace.re := by
  have hh := tracePair_mono_right ha h
  simpa only [tracePair_smul_right, tracePair, mul_one,Matrix.mul_smul,
    Matrix.trace_smul,Complex.smul_re,smul_eq_mul] using hh

omit [Fintype m] [DecidableEq m] in
theorem lifted_hermitian (V : Matrix m (Fin n) ℂ) {X : QuantumMatrix n} (hX : X.IsHermitian) :
    (liftState V X).IsHermitian := by
  simp only [liftState, IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq,Matrix.mul_assoc]

theorem compress_control {A P X : Mat m} (ha : A.PosSemidef)
    (hp : P.IsHermitian) (hpp : P*P=P) (hx : X.IsHermitian)
    (H : ℝ) {C g : ℝ} (hg : 0 < g) (h : squareError X H ≼ C • 1) :
    tracePair (compress P A) (squareError (compress P X) H) ≤
      (1+g)*tracePair A (squareError X H) + (1+g⁻¹)*(C*tracePair A (1-P)) := by
  have hc := tracePair_mono_left (compress_le_with_leakage hp ha hg) (squareError_psd hx H)
  rw [tracePair_add_left,tracePair_smul_left,tracePair_smul_left] at hc
  refine (trace_compressed_sq ha hp hpp hx H).trans (hc.trans ?_)
  rw [← trace_leakage hpp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (trace_bounded (leakage_posSemidef hp ha) h)
    (by positivity))

def liftedComponent (a : FiniteQuantumMeasurements d n) (V : Matrix m (Fin n) ℂ) (B : ℝ)
    (z : Signal d) (j : Fin d) := liftState V (component a B z j)

omit [Fintype m] [DecidableEq m] in
theorem lifted_directional (a : FiniteQuantumMeasurements d n) (V : Matrix m (Fin n) ℂ)
    {B : ℝ} (hB : 0 ≤ B) (e z : Signal d) :
    directional (fun j => e j) (liftedComponent a V B z) =
      liftState V (operatorMoment (a.bob.outcome z) (along B e)) := by
  rw [← component_along a hB]
  simp only [directional,liftedComponent,liftState,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem centered_moment (a : FiniteQuantumMeasurements d n) (z : Signal d)
    {e : Signal d} (he : ‖e‖ = 1) {B : ℝ} (hB : 0 ≤ B) (H : ℝ) :
    let X := operatorMoment (a.bob.outcome z) (along B e)
    squareError X H ≼ (B+|H|)^2 • 1 ∧
      squareError X H ≼ operatorMoment (a.bob.outcome z) (fun v => (along B e v - H)^2) := by
  have h := along_bound hB he
  have hf := along_meas B e
  have heq := operatorMoment_sub_const (a.bob.outcome z) (a.bob_total z) _ hf h H
  have hb (v : Signal d) : |along B e v - H| ≤ B+|H| :=
    (abs_sub _ _).trans (add_le_add (h v) le_rfl)
  dsimp only [squareError]
  rw [← heq]
  exact ⟨moment_bound a z (hf.sub measurable_const) (by positivity) hb,
    receiver_moment_square_le a z _ (hf.sub measurable_const) (by positivity) hb⟩

theorem rare_row (a : FiniteQuantumMeasurements d n) (z : Signal d)
    {V : Matrix m (Fin n) ℂ} (hV : Vᴴ*V=1) {P : Mat m} (hp : P.IsHermitian) (hpp : P*P=P)
    {A : QuantumMatrix n} (ha : A.PosSemidef) {e : Signal d} (he : ‖e‖=1)
    {B H g : ℝ} (hB : 0 ≤ B) (hg : 0 < g) :
    let Z := compress P (directional (fun j => e j) (liftedComponent a V B z))
    tracePair (compress P (liftState V A)) (squareError Z H) ≤
      (1+g) * tracePair A (operatorMoment (a.bob.outcome z) (fun v => (along B e v - H)^2)) +
        (1+g⁻¹) * ((B+|H|)^2 * tracePair (liftState V A) (1-P)) := by
  have hh := centered_moment a z he hB H
  have hc : H^2 ≤ (B+|H|)^2 := by
    rw [← sq_abs H]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left hB) 2
  have hm := receiver_moment_hermitian a z _ (along_meas B e) hB (along_bound hB he)
  dsimp only
  rw [lifted_directional a V hB]
  refine (compress_control (A := liftState V A) (ha.mul_mul_conjTranspose_same V) hp hpp (lifted_hermitian V hm)
    H hg (lifted_le hV hc hh.1)).trans ?_
  rw [trace_lifted_sq hV]
  exact add_le_add (mul_le_mul_of_nonneg_left (tracePair_mono_right ha hh.2) (by positivity)) le_rfl

#print axioms rare_row
end
end Journal.LiftReadout
