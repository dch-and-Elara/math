import Network.FormatSaturationDAG
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Network

open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal

section Haar

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [IsAddHaarMeasure (volume : Measure Y)]

private theorem saturation_image_null [MeasureSpace X] [BorelSpace X]
    [IsAddHaarMeasure (volume : Measure X)] {C : NNReal} {f : X → X} (hf : LipschitzWith C f)
    {S : Set X} (hS : volume S = 0) : volume (f '' S) = 0 := by
  let ν : Measure X := Measure.hausdorffMeasure (Module.finrank ℝ X)
  have : IsAddHaarMeasure ν := inferInstanceAs
    (IsAddHaarMeasure (Measure.hausdorffMeasure (Module.finrank ℝ X) : Measure X))
  have ha : ν ≪ (volume : Measure X) := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hb : (volume : Measure X) ≪ ν := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply hb
  apply le_antisymm _ zero_le
  calc
    ν (f '' S) ≤ (C : ENNReal) ^ (Module.finrank ℝ X : ℝ) * ν S :=
      hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) _
    _ = 0 := by rw [ha hS,mul_zero]

/-- A lower-dimensional Lipschitz image is null for the target Haar
measure. The Hausdorff exponent is the target dimension. -/
theorem saturation_lower_image [MeasurableSpace X] [BorelSpace X]
    (hd : Module.finrank ℝ X < Module.finrank ℝ Y)
    (f : X → Y) (C : NNReal) (hf : LipschitzWith C f) : volume (range f) = 0 := by
  let n : ℝ := Module.finrank ℝ Y
  let ν : Measure Y := Measure.hausdorffMeasure n
  have : IsAddHaarMeasure ν := inferInstanceAs
    (IsAddHaarMeasure (Measure.hausdorffMeasure (Module.finrank ℝ Y) : Measure Y))
  have ha : (volume : Measure Y) ≪ ν := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hdim : (Module.finrank ℝ X : ℝ) < n := by simpa only [n,Nat.cast_lt] using hd
  have hX : (Measure.hausdorffMeasure n : Measure X) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt hdim
  apply ha
  apply le_antisymm _ zero_le
  rw [← image_univ]
  calc
    ν (f '' univ) ≤ (C : ENNReal)^n * Measure.hausdorffMeasure n (univ : Set X) :=
      hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) univ
    _ = 0 := by simp [hX]

private theorem saturation_critical_end (F : Y → Y) {C : NNReal} (hF : LipschitzWith C F) :
    volume (F '' {x | ¬ ∃ D : Y ≃L[ℝ] Y, HasFDerivAt F (D : Y →L[ℝ] Y) x}) = 0 := by
  let N := {x : Y | ¬ DifferentiableAt ℝ F x}
  let Z := {x : Y | DifferentiableAt ℝ F x ∧ (fderiv ℝ F x).det = 0}
  have hn : volume N = 0 := by
    exact (ae_iff.mp (hF.ae_differentiableAt (μ := volume)))
  have hZ : volume (F '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun _ xh => xh.1.hasFDerivAt.hasFDerivWithinAt) (fun _ xh => xh.2)
  refine measure_mono_null (t := (F '' N) ∪ F '' Z) ?_
    (measure_union_null (saturation_image_null hF hn) hZ)
  rintro _ ⟨x,hx,rfl⟩
  by_cases hx' : DifferentiableAt ℝ F x
  · right
    refine ⟨x,⟨hx',?_⟩,rfl⟩
    by_contra hdet
    let D := (fderiv ℝ F x).toLinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
    have he : (D.toContinuousLinearEquiv : Y →L[ℝ] Y) = fderiv ℝ F x := by
      ext t
      exact LinearMap.equivOfIsUnitDet_apply _ t
    exact hx ⟨D.toContinuousLinearEquiv,he.symm ▸ hx'.hasFDerivAt⟩
  · exact Or.inl ⟨x,hx',rfl⟩

/-- Rademacher and the determinant-zero image lemma after a linear chart
between the two equal-dimensional real normed spaces. -/
theorem saturation_critical_image (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (H : X → Y) (C : NNReal) (hH : LipschitzWith C H) :
    volume (H '' {z | ¬ ∃ D : X ≃L[ℝ] Y, HasFDerivAt H (D : X →L[ℝ] Y) z}) = 0 := by
  let e : Y ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq hd.symm
  let F : Y → Y := H ∘ e
  refine measure_mono_null (t := F '' {z | ¬ ∃ D : Y ≃L[ℝ] Y,
    HasFDerivAt F (D : Y →L[ℝ] Y) z}) ?_
    (saturation_critical_end F (hH.comp e.lipschitzWith))
  rintro _ ⟨z,hz,rfl⟩
  have heq : F (e.symm z) = H z := congrArg H (e.apply_symm_apply z)
  refine ⟨e.symm z,?_ ,heq⟩
  rintro ⟨D,hD⟩
  apply hz
  refine ⟨e.symm.trans D,?_⟩
  have hcomp := hD.comp z e.symm.hasFDerivAt
  have he : F ∘ e.symm = H := funext fun x => congrArg H (e.apply_symm_apply x)
  rwa [he] at hcomp

end Haar
end Network
