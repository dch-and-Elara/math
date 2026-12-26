import LiftReadout.Row
import FineCaps.Basic
import CentralReadout.Window

namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.QuantumCaps
open Journal.QuantumGeometry Journal.CentralReadout Journal.FineCaps Journal.SectorEffort
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {m : Type} [Fintype m] [DecidableEq m] {d n : ℕ}
variable {s ρ σ η ε t ζ κ U : ℝ} {F : FineSectors d s ρ σ η ε t ζ}
  {p : FiniteQuantumPolicy d n}
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

theorem liftedComponent_sq (a : FiniteQuantumMeasurements d n) {V : Matrix m (Fin n) ℂ}
    (hV : Vᴴ * V = 1) {B : ℝ} (hB : 0 ≤ B) (z : Signal d) (j : Fin d) :
    liftedComponent a V B z j * liftedComponent a V B z j ≼ B^2 • 1 := by
  have h : squareError (component a B z j) 0 ≼ B^2 • 1 := by
    simpa only [component,squareError,zero_smul,sub_zero] using
      moment_bound a z (coord_meas B j) hB (coord_bound hB j)
  simpa only [liftedComponent,squareError, zero_smul,sub_zero] using
    lifted_le hV (by simp [sq_nonneg]) h

theorem common_central (L : LiftedCaps F κ p U m) {B : ℝ} (hB : 0 ≤ B) (z : Signal d) :
    let X := liftedComponent p.toFiniteQuantumMeasurements L.J B z
    tracePair L.R (∑ j, X j * X j) ≤
      clippedSecondMoment B p.toNonSignaling z + d * (B^2 * (3*t^κ)) := by
  let X := liftedComponent p.toFiniteQuantumMeasurements L.J B z
  let Y := component p.toFiniteQuantumMeasurements B z
  have htrace : (L.R-liftState L.J p.rho).trace.re ≤ 3*t^κ := by
    rw [Matrix.trace_sub,Complex.sub_re,trace_liftState L.J L.isometry,p.rho_trace,Complex.one_re]
    linarith only [L.reference_trace_le]
  have hi (j : Fin d) : tracePair L.R (X j * X j) ≤
      tracePair p.rho (Y j * Y j) + B^2 * (3*t^κ) := by
    have ha := trace_bounded L.reference_dominates
      (liftedComponent_sq p.toFiniteQuantumMeasurements L.isometry hB z j)
    have he : tracePair (liftState L.J p.rho) (X j * X j) = tracePair p.rho (Y j * Y j) := by
      simpa only [X,Y,liftedComponent, squareError,zero_smul,sub_zero] using
        trace_lifted_sq L.isometry p.rho (Y j) 0
    change tracePair (L.R-liftState L.J p.rho) (X j*X j) ≤ _ at ha
    rw [tracePair_sub_left, he] at ha
    exact sub_le_iff_le_add'.mp (ha.trans (mul_le_mul_of_nonneg_left htrace (sq_nonneg _)))
  dsimp only
  rw [tracePair_sum_right]
  refine (Finset.sum_le_sum (fun j _ => hi j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (moment_square_sum_le_clipped_integral hB p z) le_rfl

def localDecoder (L : LiftedCaps F κ p U m) (B : ℝ) (z : Signal d) (i : F.Index) : Mat m :=
  compress (L.P i) (directional (fun j => unitDirection (F.center i) j)
    (liftedComponent p.toFiniteQuantumMeasurements L.J B z))

theorem localDecoder_hermitian (L : LiftedCaps F κ p U m) {B : ℝ} (hB : 0 ≤ B)
    (z : Signal d) (i : F.Index) : (localDecoder L B z i).IsHermitian := by
  have hf := directional_hermitian (fun j => unitDirection (F.center i) j)
    (liftedComponent p.toFiniteQuantumMeasurements L.J B z)
    (fun j => lifted_hermitian L.J (component_hermitian p.toFiniteQuantumMeasurements hB z j))
  simpa only [localDecoder,compress,(L.projection_hermitian i).eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (L.P i) hf

theorem active_central (L : LiftedCaps F κ p U m) {B : ℝ} (hB : 0 ≤ B) (z : Signal d)
    (S : Finset F.Index) (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1 = j.1) :
    (∑ i ∈ S, tracePair (L.τ i) (localDecoder L B z i * localDecoder L B z i)) ≤
      clippedSecondMoment B p.toNonSignaling z + d * (B^2 * (3*t^κ)) := by
  have he (i : F.Index) : ∑ j, (unitDirection (F.center i) j)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_unitDirection (F.center_norm_pos i), one_pow]
  have hh := allocate_central S L.P L.τ L.τ L.R
    (liftedComponent p.toFiniteQuantumMeasurements L.J B z) (fun i j => unitDirection (F.center i) j)
    L.reference_pos (fun j => lifted_hermitian L.J (component_hermitian _ hB z j))
    (fun i _ => L.projection_hermitian i) (fun i _ => L.projection_idem i)
    (fun i hi j hj hij => L.sector_orthogonal i j hij (hs i hi j hj hij))
    (fun i _ => L.cap_pos i) (fun i _ => L.cap_le i) (fun i _ => L.cap_supported i)
    (fun i _ => L.cap_pos i) (fun i _ => loewner_refl _) (fun i _ => he i)
  exact (hh.1.trans hh.2).trans (common_central L hB z)

#print axioms active_central
end
end Journal.LiftReadout
