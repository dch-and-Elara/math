
import Gaussian.RareParameters
import Gaussian.SaddleMaximum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Journal.Gaussian

open MeasureTheory Set

/-- The two-density overlap factor in the estimation penalty of r2. -/
noncomputable def overlapFactor (x y : ℝ) : ℝ := x * y / (x + y)

theorem overlapFactor_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < overlapFactor x y :=
  div_pos (mul_pos hx hy) (add_pos hx hy)

theorem overlapFactor_le_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    overlapFactor x y ≤ x := by
  unfold overlapFactor
  rw [div_le_iff₀ (add_pos hx hy)]
  nlinarith [sq_nonneg x]

theorem overlapFactor_le_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    overlapFactor x y ≤ y := by
  unfold overlapFactor
  rw [div_le_iff₀ (add_pos hx hy)]
  nlinarith [sq_nonneg y]

noncomputable def crossoverKernel (c p v : ℝ) : ℝ :=
  overlapFactor (Real.exp (-c * v)) (p * Real.exp v)

theorem crossoverKernel_pos {c p : ℝ} (hp : 0 < p) (v : ℝ) :
    0 < crossoverKernel c p v :=
  overlapFactor_pos (Real.exp_pos _) (mul_pos hp (Real.exp_pos _))

theorem crossoverKernel_integrable {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Integrable (crossoverKernel c p) := by
  have hcA : Continuous (fun v : ℝ => Real.exp (-c * v)) := by fun_prop
  have hcB : Continuous (fun v : ℝ => p * Real.exp v) := by fun_prop
  have hco : Continuous (crossoverKernel c p) :=
    (hcA.mul hcB).div (hcA.add hcB) (fun v =>
      (add_pos (Real.exp_pos _) (mul_pos hp (Real.exp_pos v))).ne')
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine ((integrableOn_exp_Iic 0).const_mul p).mono' hco.aestronglyMeasurable
      (ae_of_all _ (fun v => ?_))
    rw [Real.norm_of_nonneg (crossoverKernel_pos hp v).le]
    exact overlapFactor_le_right (Real.exp_pos _) (mul_pos hp (Real.exp_pos v))
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).mono' hco.aestronglyMeasurable
      (ae_of_all _ (fun v => ?_))
    rw [Real.norm_of_nonneg (crossoverKernel_pos hp v).le]
    exact overlapFactor_le_left (Real.exp_pos _) (mul_pos hp (Real.exp_pos v))

/-- The constant K used in r2's first-gain coefficient. -/
noncomputable def crossoverConstant (σ : ℝ) : ℝ :=
  signalRadius σ ^ 2 *
    ∫ v, crossoverKernel (crossoverSlope σ) (ProbabilityTheory.gaussianPDFReal 0 1 0) v

theorem crossoverConstant_pos {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < crossoverConstant σ := by
  have ha := signalRadius_gt_two hσ
  have hc : 0 < crossoverSlope σ := by unfold crossoverSlope; linarith
  have hφ := ProbabilityTheory.gaussianPDFReal_pos 0 1 0 (by norm_num)
  have hi := crossoverKernel_integrable hc hφ
  have hpos (v : ℝ) :
      0 < crossoverKernel (crossoverSlope σ) (ProbabilityTheory.gaussianPDFReal 0 1 0) v :=
    crossoverKernel_pos hφ v
  have hs : Function.support
      (crossoverKernel (crossoverSlope σ) (ProbabilityTheory.gaussianPDFReal 0 1 0)) = univ := by
    ext v
    simp [Function.mem_support, (hpos v).ne']
  have hint : 0 < ∫ v,
      crossoverKernel (crossoverSlope σ) (ProbabilityTheory.gaussianPDFReal 0 1 0) v := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun v => (hpos v).le)) hi, hs]
    simp
  exact mul_pos (sq_pos_of_pos (by linarith)) hint

#print axioms crossoverKernel_integrable
#print axioms crossoverConstant_pos

end Journal.Gaussian
