import Gaussian.Exponent
import CentralReceiver.Finite

namespace Journal.Gaussian
open Coarse Comparison ComparisonBound Posterior MeasureTheory Set CentralReceiver
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d : ℕ}

private theorem cross_control {t η : ℝ} (ht : 0 < t) (he : 0 < η) (z r : Signal d)
    {x y a b : ℝ} (hx : x = ‖z‖^2) (hy : y = ‖r‖^2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a = x ∨ b = y) :
    -(t*η)*(2 * ⟪z,r⟫_ℝ - x) ≤ (t*η + η^2)*x + (t*η)^2*y + a + t^2*b := by
  subst x y
  have h₀ := mul_le_mul_of_nonneg_left
    (abs_le.mp (abs_real_inner_le_norm z r)).1 (mul_pos ht he).le
  rcases h with h|h
  · rw [h]
    linarith only [h₀,sq_nonneg (‖z‖-t*η*‖r‖),sq_nonneg (η*‖z‖),mul_nonneg (sq_nonneg t) hb]
  · rw [h]
    linarith only [h₀,sq_nonneg (η*‖z‖-t*‖r‖),sq_nonneg (t*η*‖r‖),ha]

/-- A two-region Young inequality, under the same affine measure throughout. -/
theorem rareCorrection_split {σ γ t η : ℝ} (ht : 0 < t) (he : 0 < η)
    {p : NonSignalingPolicy d} (hp : NearGain σ γ t p) :
    let a := affineSlope σ t
    let β := gain (a*σ)
    let R := observationScale t
    let μ := law σ p (affineAction a)
    let D := Coarse.discarded d a (R/4)
    let I := {s : Transcript d | ‖s.1.1‖ ≤ η*R}
    let J := {s : Transcript d | η*R ≤ ‖s.1.1‖}
    let Z := fun s : Transcript d => ‖zeroResidual a β s‖^2
    let V := fun s : Transcript d => ‖receiverOffset β s‖^2;
    -(t*η)*rareCorrection σ t p ≤
      (t*η+η^2)*(∫ s in D, Z s ∂μ) + (t*η)^2*(∫ s in D, V s ∂μ) +
        (∫ s in D ∩ I, Z s ∂μ) + t^2*(∫ s in J, V s ∂μ) := by
  intro a β R μ D I J Z V
  have hI : MeasurableSet I := measurableSet_le (by fun_prop) measurable_const
  have hJ : MeasurableSet J := measurableSet_le measurable_const (by fun_prop)
  have hz := law_memLp_zeroResidual σ a β p
  have hv := (receiverOffset_moments_of_static_bound σ a β 0 _ p le_rfl (hp.bounded.static σ)).2
  have hZ : Integrable Z μ := hz.integrable_norm_pow (by decide)
  have hV : Integrable V μ := hv.integrable_norm_pow (by decide)
  have hc : Integrable (discardedCorrection a β) μ :=
    ((integrable_inner_of_memLp (measurable_zeroResidual _ _) (measurable_receiverOffset _) hz hv).const_mul 2).sub hZ
  have hA := hZ.const_mul (t*η+η^2)
  have hB := hV.const_mul ((t*η)^2)
  have hC := hZ.indicator hI
  have hE := (hV.indicator hJ).const_mul (t^2)
  have h := integral_mono (μ := μ.restrict D) (hc.const_mul (-(t*η))).restrict
    (((hA.add hB).add hC).add hE).restrict (fun s => by
      apply cross_control ht he (zeroResidual a β s) (receiverOffset β s) rfl rfl
        (indicator_nonneg (fun _ _ => sq_nonneg _) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
      exact (le_total ‖s.1.1‖ (η*R)).imp (fun h => indicator_of_mem (show s ∈ I from h) _)
        (fun h => indicator_of_mem (show s ∈ J from h) _))
  have e₁ := integral_add (μ := μ.restrict D) ((hA.add hB).add hC).restrict hE.restrict
  have e₂ := integral_add (μ := μ.restrict D) (hA.add hB).restrict hC.restrict
  have e₃ := integral_add (μ := μ.restrict D) hA.restrict hB.restrict
  simp only [Pi.add_apply] at h e₁ e₂ e₃
  rw [e₁,e₂,e₃, integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul,setIntegral_indicator hI,setIntegral_indicator hJ] at h
  have heq : rareCorrection σ t p = ∫ s in D, discardedCorrection a β s ∂μ := by
    unfold rareCorrection
    dsimp only
    rw [clippedLaw_restrict_eq_affine_discarded]
  rw [heq]
  apply h.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hV.restrict (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => h.2)) (sq_nonneg t))

theorem reduce_correction_moments {t η A B q R C Z V I J : ℝ} (ht : 0 < t) (hη : t ≤ η)
    (ha : 0 < A) (hq : 0 ≤ q)
    (h : -(t*η)*C ≤ (t*η+η^2)*Z + (t*η)^2*V + I + t^2*J)
    (hz : Z ≤ A*t^2*q*R^2) (hv : V ≤ B*q*R^2)
    (hi : I ≤ A*(η^2+t^2)*t^2*q*R^2) (hj : J ≤ η^2*q*R^2) :
    -((4*A+B+1)*η*t*q*R^2) ≤ C := by
  have he := ht.trans_le hη
  have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ t*η+η^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg (t*η))
  have h3 := mul_le_mul_of_nonneg_left hj (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη he.le)
    (show 0 ≤ A*t^2*q*R^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hη 2)
    (show 0 ≤ A*t^2*q*R^2 by positivity)
  apply (mul_le_mul_iff_right₀ (mul_pos ht he)).mp
  linarith only [h,h1,h2,h3,h4,h5,hi]

#print axioms rareCorrection_split
end Journal.Gaussian
