import Network.FormatCurveNetwork
import Network.FormatCurveApprox
import Network.FormatFanoRMS

namespace Network
open Set MeasureTheory
open scoped NNReal
noncomputable section

theorem curve_continuous {m : ℕ} (a : Fin m → ℝ) : Continuous (formatCurve a) := by
  apply continuous_pi
  intro j
  refine Fin.cases continuous_id (fun i => ?_) j
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id)

def curveLaw {m : ℕ} (a : Fin m → ℝ) : Measure (Block (m+1)) :=
  formatUnitUniform.map (formatCurve a)

instance {m : ℕ} (a : Fin m → ℝ) : IsProbabilityMeasure (curveLaw a) :=
  ⟨by rw [curveLaw, Measure.map_apply (curve_continuous a).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem curve_unit_null_singleton : NullSingletonClass formatUnitUniform :=
  inferInstanceAs (NullSingletonClass ((volume : Measure ℝ).restrict (Icc 0 1)))

def curveBlock {m : ℕ} (a : Fin m → ℝ) (d : ℕ) (t : Block d) : Block (d*(m+1)) :=
  fun k => let j := finProdFinEquiv.symm k; formatCurve a (t j.1) j.2

def curveParameters {m : ℕ} (d : ℕ) (x : Block (d*(m+1))) : Block d :=
  fun j => x (finProdFinEquiv (j,0))

@[simp] theorem curveParameters_block {m d : ℕ} (a : Fin m → ℝ) (t : Block d) :
    curveParameters d (curveBlock a d t) = t := by
  funext j
  simp [curveParameters,curveBlock]

theorem curveBlock_continuous {m : ℕ} (a : Fin m → ℝ) (d : ℕ) : Continuous (curveBlock a d) := by
  apply continuous_pi
  intro k
  let j : Fin d × Fin (m+1) := finProdFinEquiv.symm k
  exact ((continuous_apply j.2).comp (curve_continuous a)).comp (continuous_apply j.1)

def curveRawLaw {m : ℕ} (a : Fin m → ℝ) (d : ℕ) : Measure (Block (d*(m+1))) :=
  (Measure.pi (fun _ : Fin d => formatUnitUniform)).map (curveBlock a d)

instance {m : ℕ} (a : Fin m → ℝ) (d : ℕ) : IsProbabilityMeasure (curveRawLaw a d) :=
  ⟨by rw [curveRawLaw, Measure.map_apply (curveBlock_continuous a d).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem curveRawLaw_sign_null {m d : ℕ} (a : Fin m → ℝ) (ha : LinearIndependent ℚ a)
    {A : Set (Block (d*(m+1)))} (F : Finset (MvPolynomial (Fin (d*(m+1))) ℝ))
    (hs : FormatSignConditions F A) (hA : MeasurableSet A) (thin : interior A = ∅) :
    curveRawLaw a d A = 0 := by
  let _ := curve_unit_null_singleton
  let flat (x : Fin d → Block (m+1)) (i : Fin (d*(m+1))) :=
    x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hflat : Measurable flat := Measurable.of_eval fun i =>
    (measurable_pi_apply (finProdFinEquiv.symm i).2).comp (measurable_pi_apply (finProdFinEquiv.symm i).1)
  change (Measure.pi (fun _ : Fin d => formatUnitUniform)).map
    (flat ∘ fun t i => formatCurve a (t i)) A = 0
  have hm : Measurable (fun (t : Block d) i => formatCurve a (t i)) :=
    Measurable.of_eval fun i => (curve_continuous a).measurable.comp (measurable_pi_apply i)
  rw [← Measure.map_map hflat hm, Measure.pi_map_pi (fun _ => (curve_continuous a).measurable.aemeasurable),
    Measure.map_apply hflat hA]
  exact format_curve_product_sign_null a ha formatUnitUniform isCompact_Icc formatUnitUniform_supported F hs thin

theorem curve_lipschitz {m : ℕ} (a : Fin m → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      dist (formatCurve a x) (formatCurve a y) ≤ C * dist x y := by
  let K (i : Fin m) : ℝ := |a i| * Real.exp |a i|
  let C := 1 + ∑ i, K i
  have hK (i : Fin m) : 0 ≤ K i := by dsimp [K]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hK i)]
  refine ⟨C,hC,fun x hx y hy => (dist_pi_le_iff (by positivity : 0 ≤ C * dist x y)).mpr ?_⟩
  intro j
  refine Fin.cases (le_mul_of_one_le_left dist_nonneg hC) (fun i => ?_) j
  have hd (z : ℝ) : HasDerivAt (fun t => Real.exp (a i*t)) (Real.exp (a i*z)*a i) z := by
    simpa using ((hasDerivAt_id z).const_mul (a i)).exp
  have hb (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖Real.exp (a i*z)*a i‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    have hv : a i*z ≤ |a i| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans
        (mul_le_of_le_one_right (abs_nonneg _) hz.2)
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) (abs_nonneg _)).trans
    have hsum := Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ i)
    change K i ≤ C
    dsimp [C]
    linarith
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) hb hy hx

end
#print axioms curveRawLaw_sign_null
#print axioms curve_lipschitz
end Network
