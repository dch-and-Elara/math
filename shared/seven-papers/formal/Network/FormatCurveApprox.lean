import Network.FormatCurve
import Network.FormatProduct
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Network

open Set Polynomial MeasureTheory Filter
open scoped _root_.Topology NNReal ENNReal

private noncomputable def formatPrimitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun k a => monomial (k+1) (a/(k+1))

private theorem formatPrimitive_derivative (p : ℝ[X]) : (formatPrimitive p).derivative = p := by
  calc
    _ = p.sum (fun k a => monomial k a) := by
      unfold formatPrimitive Polynomial.sum
      rw [derivative_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity : ((k:ℝ)+1) ≠ 0)]
    _ = _ := p.sum_monomial_eq

private theorem formatPrimitive_eval_zero (p : ℝ[X]) : (formatPrimitive p).eval 0 = 0 := by
  unfold formatPrimitive Polynomial.sum
  change evalRingHom 0 _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  change (monomial (k+1) (p.coeff k/(k+1)) : ℝ[X]).eval 0 = 0
  simp only [eval_monomial, pow_succ, mul_zero]

/-- Approximate the derivative on the interval, then integrate its
    polynomial. The gain depends on the exponential rate, uniformly over
    all requested accuracies at most one. -/
theorem format_exp_polynomial_approx {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ p : ℝ[X],
      (∀ x ∈ Icc (0:ℝ) 1, |p.eval x - Real.exp (a*x)| ≤ ε) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ‖p.derivative.eval x‖ ≤ a*Real.exp a+1 := by
  let F (x : ℝ) := Real.exp (a*x)
  let D (x : ℝ) := a*Real.exp (a*x)
  have hD : Continuous D := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 D hD.continuousOn ε hε
  let p := C (1:ℝ) + formatPrimitive q
  have hder : p.derivative = q := by simp [p,formatPrimitive_derivative]
  have hzero : p.eval 0 = 1 := by simp [p,formatPrimitive_eval_zero]
  have hpF (x : ℝ) : HasDerivAt (fun x => p.eval x - F x) (q.eval x-D x) x := by
    have hh : HasDerivAt F (D x) x := by
      simpa only [F,D,id_eq,mul_one,mul_comm] using (((hasDerivAt_id x).const_mul a).exp)
    rw [← hder]
    exact ((p.hasDerivAt x).sub hh)
  refine ⟨p,?_,?_⟩
  · intro x hx
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t (_ : t ∈ Icc (0:ℝ) 1) => (hpF t).hasDerivWithinAt)
      (fun t (ht : t ∈ Ico (0:ℝ) 1) => by rw [Real.norm_eq_abs]; exact (hq t (Ico_subset_Icc_self ht)).le)
      x hx
    simpa only [Real.norm_eq_abs, hzero, F, mul_zero, Real.exp_zero, sub_self, sub_zero] using
      h.trans (by simpa only [sub_zero] using mul_le_of_le_one_right hε.le hx.2)
  · intro x hx
    rw [hder, Real.norm_eq_abs]
    have hl : 0 ≤ D x := mul_nonneg ha (Real.exp_pos _).le
    have hh : D x ≤ a*Real.exp a :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right ha hx.2)) ha
    have hb := abs_lt.mp (hq x hx)
    exact abs_le.mpr ⟨by linarith only [hb.1,hl,hε₁,mul_nonneg ha (Real.exp_pos a).le],
      by linarith only [hb.2,hh,hε₁]⟩

noncomputable def formatPolynomialCurve {m : ℕ} (p : Fin m → ℝ[X]) (t : ℝ) : Block (m+1) :=
  Fin.cases t (fun i => (p i).eval t)

noncomputable def formatPolynomialCurveCode {m : ℕ} (p : Fin m → ℝ[X]) (d : ℕ) :
    IndexCode (fun _ : Fin 1 => ∅) (d*(m+1)) d ℝ ℝ :=
  ⟨fun x k => x 0 (finProdFinEquiv (k,0)), fun _ z k =>
    let i := finProdFinEquiv.symm k
    formatPolynomialCurve p (max (min (z.1 i.1) 1) 0) i.2⟩

theorem format_curve_polynomial_code {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ p : Fin m → ℝ[X],
      DecoderGains (formatPolynomialCurveCode p d)
        (Real.toNNReal (1+∑ i, (a i*Real.exp (a i)+1))) ∧
      ∀ t : Block d, (∀ k, t k ∈ Icc (0:ℝ) 1) →
        let x : Fin 1 → Block (d*(m+1)) :=
          fun _ k => let i := finProdFinEquiv.symm k; formatCurve a (t i.1) i.2
        let g := formatPolynomialCurveCode p d
        dist (g.decode 0 (g.send x,fun j => x j)) (x 0) ≤ ε := by
  choose p herr hp using fun i => format_exp_polynomial_approx (ha i) hε hε₁
  let C := 1+∑ i, (a i*Real.exp (a i)+1)
  have hnon (i : Fin m) : 0 ≤ a i*Real.exp (a i)+1 :=
    add_nonneg (mul_nonneg (ha i) (Real.exp_pos _).le) zero_le_one
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith only [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hnon i)]
  have hbound (i : Fin m) : a i*Real.exp (a i)+1 ≤ C := by
    have h := Finset.single_le_sum (f := fun j => a j*Real.exp (a j)+1) (fun j _ => hnon j) (Finset.mem_univ i)
    dsimp [C]
    linarith only [h]
  have hproj : LipschitzWith 1 (fun x : ℝ => max (min x 1) 0) := (LipschitzWith.id.min_const 1).max_const 0
  have hmem (x : ℝ) : max (min x 1) 0 ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩
  refine ⟨p,?_,?_⟩
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (zero_le_one.trans hC)]
    apply (dist_pi_le_iff (by positivity : 0 ≤ C * dist x y)).mpr
    intro k
    let j := finProdFinEquiv.symm k
    let t := max (min (x.1 j.1) 1) 0
    let u := max (min (y.1 j.1) 1) 0
    change dist (formatPolynomialCurve p t j.2) (formatPolynomialCurve p u j.2) ≤ _
    have htu : dist t u ≤ dist x y := by
      have h := hproj.dist_le_mul (x.1 j.1) (y.1 j.1)
      simp only [NNReal.coe_one,one_mul] at h
      exact h.trans ((dist_le_pi_dist _ _ _).trans (by rw [Prod.dist_eq]; exact le_max_left _ _))
    have hcoord (l : Fin (m+1)) : dist (formatPolynomialCurve p t l) (formatPolynomialCurve p u l) ≤ C*dist x y := by
      refine Fin.cases ?_ (fun l => ?_) l
      · exact htu.trans (le_mul_of_one_le_left dist_nonneg hC)
      · have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun v _ => ((p l).hasDerivAt v).hasDerivWithinAt)
          (fun v hv => (hp l v hv).trans (hbound l)) (hmem (y.1 j.1)) (hmem (x.1 j.1))
        exact (by simpa only [dist_eq_norm] using hh : dist ((p l).eval t) ((p l).eval u) ≤ C*dist t u).trans
          (mul_le_mul_of_nonneg_left htu (zero_le_one.trans hC))
    exact hcoord j.2
  · intro t ht x g
    apply (dist_pi_le_iff hε.le).mpr
    intro k
    let j := finProdFinEquiv.symm k
    change dist (formatPolynomialCurve p (max (min (x 0 (finProdFinEquiv (j.1,0))) 1) 0) j.2)
      (formatCurve a (t j.1) j.2) ≤ ε
    have he : x 0 (finProdFinEquiv (j.1,0)) = t j.1 := by
      simp only [x,Equiv.symm_apply_apply,formatCurve_parameter]
    rw [he,min_eq_left (ht j.1).2,max_eq_left (ht j.1).1]
    have hcoord (i : Fin (m+1)) : dist (formatPolynomialCurve p (t j.1) i) (formatCurve a (t j.1) i) ≤ ε := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [formatPolynomialCurve,formatCurve,Fin.cases_zero,dist_self] using hε.le
      · simpa only [formatPolynomialCurve,formatCurve,Fin.cases_succ,Real.dist_eq] using herr i _ (ht j.1)
    exact hcoord j.2

#print axioms Network.format_curve_polynomial_code

/-- Actual independent parameter law followed by the correlated raw
    vector observations, with one continuous parameter per vector. -/
noncomputable def formatCurveBlockLaw {m : ℕ} (a : Fin m → ℝ) (μ : Measure ℝ) (d : ℕ) :
    Measure (Fin 1 → Block (d*(m+1))) :=
  (Measure.pi (fun _ : Fin d => μ)).map (fun t _ k =>
    let i := finProdFinEquiv.symm k
    formatCurve a (t i.1) i.2)

/-- The one-link code sends one real value per vector. The actual
    expectation of the squared block sup error is at most `ε²`, so the
    coordinate mean squared error has the same upper bound. -/
theorem format_curve_polynomial_block_mse {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ p : Fin m → ℝ[X],
      DecoderGains (formatPolynomialCurveCode p d) (Real.toNNReal (1+∑ i, (a i*Real.exp (a i)+1))) ∧
      let g := formatPolynomialCurveCode p d
      (∫⁻ x, ENNReal.ofReal ((dist (g.decode 0 (g.send x,fun j => x j)) (x 0))^2)
        ∂formatCurveBlockLaw a μ d) ≤ ENNReal.ofReal (ε^2) := by
  obtain ⟨p,hg,hp⟩ := format_curve_polynomial_code a ha d hε hε₁
  let g := formatPolynomialCurveCode p d
  let F (t : Block d) : Fin 1 → Block (d*(m+1)) := fun _ k =>
    let i := finProdFinEquiv.symm k
    formatCurve a (t i.1) i.2
  let err (x : Fin 1 → Block (d*(m+1))) := dist (g.decode 0 (g.send x,fun j => x j)) (x 0)
  have hFm : Measurable F := by
    apply Measurable.of_eval
    intro _
    apply Measurable.of_eval
    intro k
    let i := finProdFinEquiv.symm k
    have h (j : Fin (m+1)) : Continuous (fun t : ℝ => formatCurve a t j) := by
      refine Fin.cases continuous_id (fun j => ?_) j
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (h i.2).measurable.comp (measurable_pi_apply i.1)
  have hgSend : Measurable g.send := Measurable.of_eval fun k =>
    (measurable_pi_apply (finProdFinEquiv (k,0))).comp (measurable_pi_apply 0)
  have herr : Measurable err :=
    (((hg 0).continuous.measurable.comp (hgSend.prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val))).dist
      (measurable_pi_apply 0))
  have hT : ∀ᵐ t ∂Measure.pi (fun _ : Fin d => μ), ∀ k, t k ∈ Icc (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro k
    exact (measurePreserving_eval (fun _ : Fin d => μ) k).quasiMeasurePreserving.ae (ae_iff.mpr hμ)
  refine ⟨p,hg,?_⟩
  change (∫⁻ x, ENNReal.ofReal ((err x)^2) ∂(Measure.pi (fun _ : Fin d => μ)).map F) ≤ _
  have hErrm : Measurable (fun x => ENNReal.ofReal ((err x)^2)) :=
    ENNReal.measurable_ofReal.comp (herr.pow_const 2)
  rw [lintegral_map hErrm hFm]
  calc
    _ ≤ ∫⁻ _ : Block d, ENNReal.ofReal (ε^2) ∂Measure.pi (fun _ : Fin d => μ) := by
      apply lintegral_mono_ae
      filter_upwards [hT] with t ht
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hp t ht) 2)
    _ = _ := by simp

#print axioms Network.format_curve_polynomial_block_mse

/-- The actual compact raw curve has Hausdorff dimension one. Its first
    coordinate is a globally nonexpanding inverse on the image. -/
theorem format_curve_hausdorff_dimension {m : ℕ} (a : Fin m → ℝ) :
    dimH (formatCurve a '' Icc (0:ℝ) 1) = 1 := by
  have hd : Differentiable ℝ (formatCurve a) := by
    apply differentiable_pi.mpr
    intro i
    refine Fin.cases differentiable_id (fun j => ?_) i
    intro x
    exact (((hasDerivAt_id x).const_mul (a j)).exp).differentiableAt
  have ha : AntilipschitzWith 1 (formatCurve a) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simpa only [NNReal.coe_one, one_mul, formatCurve_parameter] using
      dist_le_pi_dist (formatCurve a x) (formatCurve a y) 0
  have he : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [← segment_eq_Icc zero_le_one]
    exact Real.dimH_segment (by norm_num)
  rw [← he]
  exact le_antisymm hd.differentiableOn.dimH_image_le (ha.le_dimH_image _)

#print axioms Network.format_curve_hausdorff_dimension

end Network
