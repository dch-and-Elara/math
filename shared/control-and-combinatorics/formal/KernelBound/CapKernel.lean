import KernelBound.Steering
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Journal.KernelBound

open MeasureTheory Set Filter Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology InnerProductSpace

section IndicatorKernel

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

noncomputable def overlapKernel (μ : Measure X) (D : I → Set X) : Matrix I I ℝ :=
  Matrix.of fun i j => μ.real (D i ∩ D j)

omit [Fintype I] in
theorem overlapKernel_diag (μ : Measure X) (D : I → Set X) (i : I) :
    overlapKernel μ D i i = μ.real (D i) := by simp [overlapKernel]

omit [Fintype I] in
theorem overlapKernel_le (μ : Measure X) [IsFiniteMeasure μ] (D : I → Set X) (i j : I) :
    overlapKernel μ D i j ≤ μ.real (D i) := measureReal_mono Set.inter_subset_left

private noncomputable def indicatorOne (D : Set X) : X → ℝ := D.indicator (fun _ => 1)

omit [MeasurableSpace X] in
private theorem indicatorOne_mul (D E : Set X) :
    (fun z => indicatorOne D z * indicatorOne E z) = indicatorOne (D ∩ E) := by
  classical
  funext z
  by_cases hd : z ∈ D <;> by_cases he : z ∈ E <;> simp [indicatorOne, hd, he]

private theorem integral_centered_indicators (μ : Measure X) [IsProbabilityMeasure μ]
    {D E : Set X} (hD : MeasurableSet D) (hE : MeasurableSet E) {F : ℝ}
    (hDF : μ.real D = F) (hEF : μ.real E = F) :
    (∫ z, (indicatorOne D z - F) * (indicatorOne E z - F) ∂μ) = μ.real (D ∩ E) - F ^ 2 := by
  have hDi : Integrable (indicatorOne D) μ := (integrable_const _).indicator hD
  have hEi : Integrable (indicatorOne E) μ := (integrable_const _).indicator hE
  have hDE : Integrable (indicatorOne (D ∩ E)) μ := (integrable_const _).indicator (hD.inter hE)
  have hlin : Integrable (fun z => F * indicatorOne D z + F * indicatorOne E z) μ :=
    (hDi.const_mul _).add (hEi.const_mul _)
  have h : (fun z => (indicatorOne D z - F) * (indicatorOne E z - F)) =
      fun z => indicatorOne (D ∩ E) z - (F * indicatorOne D z + F * indicatorOne E z) + F ^ 2 := by
    funext z
    rw [← congrFun (indicatorOne_mul D E) z]
    ring
  have hs : Integrable (fun z => indicatorOne (D ∩ E) z -
      (F * indicatorOne D z + F * indicatorOne E z)) μ := hDE.sub hlin
  rw [h, integral_add hs (integrable_const (F ^ 2)), integral_sub hDE hlin,
    integral_add (hDi.const_mul _) (hEi.const_mul _)]
  simp only [integral_const_mul, indicatorOne, integral_indicator_const, hD, hE, hD.inter hE,
    smul_eq_mul, mul_one, hDF, hEF, integral_const, probReal_univ]
  ring

private theorem centered_indicators_integrable (μ : Measure X) [IsFiniteMeasure μ]
    {D E : Set X} (hD : MeasurableSet D) (hE : MeasurableSet E) (F : ℝ) :
    Integrable (fun z => (indicatorOne D z - F) * (indicatorOne E z - F)) μ := by
  have hDi : Integrable (indicatorOne D) μ := (integrable_const _).indicator hD
  have hEi : Integrable (indicatorOne E) μ := (integrable_const _).indicator hE
  have hDE : Integrable (indicatorOne (D ∩ E)) μ := (integrable_const _).indicator (hD.inter hE)
  have h : (fun z => (indicatorOne D z - F) * (indicatorOne E z - F)) =
      fun z => indicatorOne (D ∩ E) z - (F * indicatorOne D z + F * indicatorOne E z) + F ^ 2 := by
    funext z
    rw [← congrFun (indicatorOne_mul D E) z]
    ring
  rw [h]
  exact (hDE.sub ((hDi.const_mul _).add (hEi.const_mul _))).add (integrable_const _)

/-- The actual overlap kernel of measurable sets of common probability `F`,
    centered by `F²`, is the Gram matrix of centered indicator functions. -/
theorem overlapKernel_centered_posSemidef (μ : Measure X) [IsProbabilityMeasure μ]
    (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)) {F : ℝ} (hF : ∀ i, μ.real (D i) = F) :
    (Matrix.of fun i j => overlapKernel μ D i j - F ^ 2).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    change μ.real (D j ∩ D i) - F ^ 2 = μ.real (D i ∩ D j) - F ^ 2
    rw [Set.inter_comm]
  let c := fun i z => indicatorOne (D i) z - F
  have hi (i j : I) : Integrable (fun z => x i * x j * (c i z * c j z)) μ :=
    (centered_indicators_integrable μ (hD i) (hD j) F).const_mul _
  have he (z : X) : (∑ i, x i * c i z) ^ 2 = ∑ i, ∑ j, x i * x j * (c i z * c j z) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hp := integral_nonneg (μ := μ) (fun z => sq_nonneg (∑ i, x i * c i z))
  simp_rw [he] at hp
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at hp
  have hsum (i : I) : (∫ z, ∑ j, x i * x j * (c i z * c j z) ∂μ) =
      ∑ j, x i * x j * (overlapKernel μ D i j - F ^ 2) := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    exact congrArg (fun a : ℝ => x i * x j * a)
      (integral_centered_indicators μ (hD i) (hD j) (hF i) (hF j))
  simp_rw [hsum] at hp
  convert hp using 1
  simp only [dotProduct, mulVec, star_trivial, Matrix.of_apply, overlapKernel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end IndicatorKernel

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

/-- Closed angular cap on the unit sphere in its inner-product description. -/
def sphericalCap (e : UnitSphere E) (r : ℝ) : Set (UnitSphere E) :=
  {z | Real.cos r ≤ ⟪(e : E), (z : E)⟫_ℝ}

theorem measurableSet_sphericalCap (e : UnitSphere E) (r : ℝ)
    [MeasurableSpace E] [BorelSpace E] : MeasurableSet (sphericalCap e r) := by
  apply IsClosed.measurableSet
  exact isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)

def angularConflict (θ : ℝ) (u v : UnitSphere E) : Prop :=
  InnerProductGeometry.angle (u : E) (v : E) < 2 * θ

variable [MeasurableSpace E] [BorelSpace E]
variable {T : Type*} {l : Filter T} {I n : T → Type*}
variable [∀ t, Fintype (I t)] [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)]

/-- Lemma 3 for the sphere and cap-intersection kernel of Section 6. The
    geometric inputs are the common cap area and the nonconflicting overlap cap. -/
theorem spherical_lemma3 (μ : Measure (UnitSphere E)) [IsProbabilityMeasure μ]
    (e : ∀ t, I t → UnitSphere E) (θ ε : ℝ) {F Δ : ℝ} (hf₀ : 0 < F ^ 2 - Δ)
    (harea : ∀ t i, μ.real (sphericalCap (e t i) (θ + ε)) = F)
    (hsep : ∀ t i j, i ≠ j → ¬ angularConflict θ (e t i) (e t j) →
      μ.real (sphericalCap (e t i) (θ + ε) ∩ sphericalCap (e t j) (θ + ε)) ≤ Δ)
    (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (rho : ∀ t, Matrix (n t) (n t) ℂ) (tau : ∀ t, I t → Matrix (n t) (n t) ℂ)
    (hρ : ∀ t, (rho t).PosSemidef) (hτ : ∀ t i, (tau t i).PosSemidef)
    (hdom : ∀ t i, tau t i ≤ rho t) (hρlim : Tendsto (fun t => (rho t).trace.re) l (𝓝 1))
    (hconf : Tendsto (fun t => conflictMass (fun i j => angularConflict θ (e t i) (e t j))
      (steeringGram (tau t))) l (𝓝 0)) :
    ∃ err : T → ℝ, Tendsto err l (𝓝 0) ∧
      ∀ t, steeringMass (tau t) ≤ (F - Δ) / (F ^ 2 - Δ) + err t := by
  let D := fun t i => sphericalCap (e t i) (θ + ε)
  have hFF : F ^ 2 ≤ F := by nlinarith [mul_nonneg hF.1 (sub_nonneg.mpr hF.2)]
  exact lemma3 (fun t => overlapKernel μ (D t)) (fun t i j => angularConflict θ (e t i) (e t j))
    hf₀ (sub_nonneg.mpr ((sub_pos.mp hf₀).le.trans hFF))
    (fun t => overlapKernel_centered_posSemidef μ (D t) (fun _ => measurableSet_sphericalCap _ _) (harea t))
    (fun t i => (overlapKernel_diag μ (D t) i).trans (harea t i))
    (fun t i j => (overlapKernel_le μ (D t) i j).trans_eq (harea t i)) hsep
    rho tau hρ hτ hdom hρlim hconf

end Sphere

end Journal.KernelBound

#print axioms Journal.KernelBound.overlapKernel_centered_posSemidef
#print axioms Journal.KernelBound.spherical_lemma3
