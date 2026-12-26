import Gaussian.PhysicalMass

namespace Journal.Gaussian
open Coarse Comparison ComparisonBound Posterior MeasureTheory Filter
  CentralReceiver ResidualBound OuterReceiver Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ}

theorem correction_integrable_discarded {σ γ t : ℝ} {p : NonSignalingPolicy d}
    (hp : NearGain σ γ t p) :
    let a := affineSlope σ t
    let h := observationScale t/4
    IntegrableOn (discardedCorrection a (gain (a*σ))) (Coarse.discarded d a h) (clippedLaw σ a h p) := by
  intro a h
  unfold IntegrableOn
  rw [clippedLaw_restrict_eq_affine_discarded]
  have hz := law_memLp_zeroResidual σ a (gain (a*σ)) p
  have hv := (receiverOffset_moments_of_static_bound σ a (gain (a*σ)) 0 _ p le_rfl (hp.bounded.static σ)).2
  exact (((integrable_inner_of_memLp (measurable_zeroResidual _ _) (measurable_receiverOffset _) hz hv).const_mul 2).sub
    (hz.integrable_norm_pow (by decide : 2 ≠ 0))).restrict

theorem correction_event_bound {σ γ t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    {p : NonSignalingPolicy d} (hp : NearGain σ γ t p)
    {E S : Set (Transcript d)}
    (hE : E ⊆ Coarse.discarded d (affineSlope σ t) (observationScale t/4)) (hs : E ⊆ S) :
    let a := affineSlope σ t
    let h := observationScale t/4
    let β := gain (a*σ)
    let μ := law σ p (affineAction a)
    let D := Coarse.discarded d a h;
    -(w*t) * (∫ s in E, discardedCorrection a β s ∂clippedLaw σ a h p) ≤
      (w*t+w^2) * (∫ s in D, ‖zeroResidual a β s‖^2 ∂μ) +
      t^2 * (∫ s in S, ‖receiverOffset β s‖^2 ∂μ) := by
  intro a h β μ D
  have hz := law_memLp_zeroResidual σ a β p
  have hv := (receiverOffset_moments_of_static_bound σ a β 0 _ p le_rfl (hp.bounded.static σ)).2
  have hZ : Integrable (fun s => ‖zeroResidual a β s‖^2) μ := hz.integrable_norm_pow (by decide)
  have hV : Integrable (fun s => ‖receiverOffset β s‖^2) μ := hv.integrable_norm_pow (by decide)
  have hc : Integrable (discardedCorrection a β) μ :=
    ((integrable_inner_of_memLp (measurable_zeroResidual _ _) (measurable_receiverOffset _) hz hv).const_mul 2).sub hZ
  have hA := hZ.const_mul (w*t+w^2)
  have hB := hV.const_mul (t^2)
  have hi := integral_mono (μ := μ.restrict E) (hc.const_mul (-(w*t))).restrict (hA.add hB).restrict
    (fun s => by
      simp only [Pi.add_apply,discardedCorrection]
      have h₀ := mul_le_mul_of_nonneg_left
        (abs_le.mp (abs_real_inner_le_norm (zeroResidual a β s) (receiverOffset β s))).1 (mul_pos hw ht).le
      linarith only [h₀,sq_nonneg (w*‖zeroResidual a β s‖ - t*‖receiverOffset β s‖)])
  simp only [Pi.add_apply] at hi
  rw [integral_add hA.restrict hB.restrict,integral_const_mul,integral_const_mul,integral_const_mul] at hi
  rw [clippedLaw_setIntegral_eq_affine_of_subset σ a h p hE]
  apply hi.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hZ.restrict (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => hE h)) (by positivity))
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hV.restrict (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => hs h)) (sq_nonneg _))

private theorem correction_event_algebra {t w q R δ P A J Z C : ℝ} (ht : 0 < t) (hw : 0 < w)
    (ha : 0 < A) (hc : -(w*t)*C ≤ (w*t+w^2)*Z + t^2*J)
    (hz : Z ≤ A*t^2*q*R^2) (hj : J ≤ w^2*q*R^2)
    (htq : q*t*R^2 ≤ δ/(2*A+1)*P) (hwq : q*w*R^2 ≤ δ/(2*A+1)*P) :
    -(δ*(t*P)) ≤ C := by
  have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ w*t+w^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hj (sq_nonneg t)
  apply (mul_le_mul_iff_right₀ (mul_pos hw ht)).mp
  have hx := mul_le_mul_of_nonneg_left htq (show 0 ≤ A*w*t^2 by positivity)
  have hy := mul_le_mul_of_nonneg_left hwq (show 0 ≤ (A+1)*w*t^2 by positivity)
  have heq : A*w*t^2 * (δ/(2*A+1)*P) + (A+1)*w*t^2 * (δ/(2*A+1)*P) =
      w*t^2*δ*P := by field_simp; ring
  linarith only [hc,h1,h2,hx,hy,heq]

theorem outer_correction (d : ℕ) {σ γ η δ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let h := observationScale t/4
      let β := gain (a*σ)
      ∀ E ⊆ Coarse.discarded d a h, E ⊆ {s : Transcript d | η*observationScale t ≤ ‖s.1.1‖} →
        -(δ*(t*rareMassScale σ t)) ≤ ∫ s in E, discardedCorrection a β s ∂clippedLaw σ a h p := by
  obtain ⟨A,hA,hz⟩ := zeroResidual_square_near d σ γ hγ
  obtain ⟨ν,hν,hj⟩ := near_affine_receiverOffset_sq_outer_source d (show 0 < σ by linarith) hγ hη
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  have hδ' : 0 < δ/(2*A+1) := by positivity
  filter_upwards [ht,hz,hj,near_power_error d hs hγ zero_lt_one 2 hδ',
    near_power_error d hs hγ (half_pos hν) 2 hδ'] with t ht hz hj htq hwq
  intro p hp a h β E hE hE'
  have he := htq p hp
  rw [Real.rpow_one] at he
  have hv := hj p hp
  dsimp only at hv
  rw [show t ^ ν = (t ^ (ν/2))^2 by rw [sq,← Real.rpow_add ht]; ring_nf] at hv
  have hw := Real.rpow_pos_of_pos ht (ν/2)
  exact correction_event_algebra ht hw hA (correction_event_bound ht hw hp hE hE')
    (hz p hp).1 hv he (hwq p hp)

#print axioms outer_correction
end Journal.Gaussian
