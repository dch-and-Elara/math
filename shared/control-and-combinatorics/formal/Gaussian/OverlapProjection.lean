import Gaussian.Pushforward
import Gaussian.CrossoverIntegral

namespace Journal.Gaussian
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

theorem overlap_variational {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (x : ℝ) :
    overlapFactor A B ≤ A*x^2 + B*(1-x)^2 := by
  rw [overlapFactor, div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (A*x - B*(1-x))]

theorem overlap_optimal {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * (b/(a+b))^2 + b * (1 - b/(a+b))^2 = overlapFactor a b := by
  unfold overlapFactor
  have hp : 0 < a+b := by positivity
  field_simp
  ring

theorem scalarDensity_pos {τ : ℝ} (ht : 0 < τ) (x : ℝ) :
    0 < scalarDensity τ x :=
  mul_pos (inv_pos.mpr ht) (gaussianPDFReal_pos _ _ _ (by norm_num))

theorem scaled_dilated {τ β : ℝ} (ht : 0 < τ) (hβ : 0 ≤ β) {e : Signal d} (he : ‖e‖ = 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (β * dilatedNoise τ x * (g ⟪e,x⟫)^2)) =
      ∫⁻ v, ENNReal.ofReal (β * scalarDensity τ v * (g v)^2) := by
  have hm : Measurable (fun v => ENNReal.ofReal (g v ^ 2)) := by fun_prop
  have hl (x : Signal d) : 0 ≤ dilatedNoise τ x :=
    mul_nonneg (by positivity) (noise_positive _).le
  simp_rw [mul_assoc, ENNReal.ofReal_mul hβ, ENNReal.ofReal_mul (hl _),
    ENNReal.ofReal_mul (scalarDensity_pos ht _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (ENNReal.ofReal β * ·) (projected_dilatedNoise ht he hm)

theorem scaled_shifted (H : ℝ) {w : ℝ} (hw : 0 ≤ w) {e : Signal d} (he : ‖e‖ = 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (w * (noiseLikelihood (x-H • e)).toReal * (g ⟪e,x⟫)^2)) =
      ∫⁻ v, ENNReal.ofReal (w * gaussianPDFReal 0 1 (v-H) * (g v)^2) := by
  have hm : Measurable (fun v => ENNReal.ofReal (g v ^ 2)) := by fun_prop
  simp_rw [mul_assoc, ENNReal.ofReal_mul hw, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (noise_finite _), ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (ENNReal.ofReal w * ·) (projected_shiftedNoise H he hm)

/-- Project onto the plateau direction. Optimize the scalar observer and
use its action as a test on the vector experiment. This does not require
the two densities to have the same transverse variance. -/
theorem overlap_projection_bound {τ β w : ℝ} (ht : 0 < τ) (hβ : 0 < β) (hw : 0 ≤ w)
    (H : ℝ) {e : Signal d} (he : ‖e‖ = 1) :
    (∫⁻ x : Signal d, ENNReal.ofReal
      (overlapFactor (β * dilatedNoise τ x) (w * (noiseLikelihood (x-H • e)).toReal))) ≤
    ∫⁻ v, ENNReal.ofReal
      (overlapFactor (β * scalarDensity τ v) (w * gaussianPDFReal 0 1 (v-H))) := by
  let a := fun v => β * scalarDensity τ v
  let b := fun v => w * gaussianPDFReal 0 1 (v-H)
  let g := fun v => b v / (a v + b v)
  have ha (v : ℝ) : 0 < a v := mul_pos hβ (scalarDensity_pos ht _)
  have hb (v : ℝ) : 0 ≤ b v := mul_nonneg hw (gaussianPDFReal_nonneg ..)
  have hm : Measurable a := measurable_const.mul <|
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp (measurable_id.div measurable_const))
  have hn : Measurable b := measurable_const.mul <|
    (measurable_gaussianPDFReal 0 1).comp (measurable_id.sub measurable_const)
  have hg : Measurable g := hn.div (hm.add hn)
  have hu : Measurable (fun x : Signal d => g ⟪e,x⟫) := hg.comp (by fun_prop)
  let A := fun x : Signal d => β * dilatedNoise τ x
  let B := fun x : Signal d => w * (noiseLikelihood (x-H • e)).toReal
  have hA (x : Signal d) : 0 < A x :=
    mul_pos hβ (mul_pos (by positivity) (noise_positive _))
  have hB (x : Signal d) : 0 ≤ B x := mul_nonneg hw ENNReal.toReal_nonneg
  have hL : Measurable (fun x => ENNReal.ofReal (A x * (g ⟪e,x⟫)^2)) :=
    ((measurable_const.mul (dilatedNoise_meas τ d)).mul (hu.pow_const 2)).ennreal_ofReal
  have hR : Measurable (fun v => ENNReal.ofReal (a v * (g v)^2)) :=
    (hm.mul (hg.pow_const 2)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (A x * (g ⟪e,x⟫)^2) +
        ENNReal.ofReal (B x * (1-g ⟪e,x⟫)^2) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (mul_nonneg (hA x).le (sq_nonneg _))
        (mul_nonneg (hB x) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (overlap_variational (hA x) (hB x) _)
    _ = (∫⁻ v, ENNReal.ofReal (a v * (g v)^2)) +
        (∫⁻ v, ENNReal.ofReal (b v * (1-g v)^2)) := by
      rw [lintegral_add_left hL]
      exact congrArg₂ (· + ·) (scaled_dilated ht hβ.le he hg)
        (scaled_shifted H hw he (g := fun v => 1-g v) (measurable_const.sub hg))
    _ = _ := by
      rw [← lintegral_add_left hR]
      apply lintegral_congr
      intro v
      rw [← ENNReal.ofReal_add (mul_nonneg (ha v).le (sq_nonneg _))
        (mul_nonneg (hb v) (sq_nonneg _))]
      exact congrArg ENNReal.ofReal (overlap_optimal (ha v) (hb v))

#print axioms overlap_projection_bound
end Journal.Gaussian

