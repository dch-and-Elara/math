import Network.SourceEntropy
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

namespace Network.Source
open Set MeasureTheory
open scoped ENNReal

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

noncomputable def conditionalMap (μ : Measure ℝ) (p : ℝ → I) (q : I → ℝ → ℝ) (i : I) : Measure ℝ := by
  classical
  exact if μ (p ⁻¹' {i}) = 0 then Measure.dirac 0 else
    (μ (p ⁻¹' {i}))⁻¹ • (μ.restrict (p ⁻¹' {i})).map (q i)

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem conditionalMap_probability {p : ℝ → I} {q : I → ℝ → ℝ} (hq : ∀ i, Measurable (q i)) (i : I) :
    IsProbabilityMeasure (conditionalMap μ p q i) := by
  classical
  constructor
  by_cases h : μ (p ⁻¹' {i}) = 0
  · simp [conditionalMap,h]
  · rw [conditionalMap,ite_eq_right h,smul_apply,smul_eq_mul,Measure.map_apply (hq i) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem conditionalMap_apply_mul {p : ℝ → I} {q : I → ℝ → ℝ} (hq : ∀ i, Measurable (q i))
    (i : I) {A : Set ℝ} (hA : MeasurableSet A) :
    μ (p ⁻¹' {i}) * conditionalMap μ p q i A = μ (q i ⁻¹' A ∩ p ⁻¹' {i}) := by
  classical
  by_cases h : μ (p ⁻¹' {i}) = 0
  · rw [h,zero_mul,measure_mono_null inter_subset_right h]
  · rw [conditionalMap,ite_eq_right h,smul_apply,smul_eq_mul,← mul_assoc,
      ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_mul,Measure.map_apply (hq i) hA,
      Measure.restrict_apply ((hq i) hA)]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem conditionalMap_supported {p : ℝ → I} {q : I → ℝ → ℝ} (hq : ∀ i, Measurable (q i))
    {U : Set ℝ} (hU : MeasurableSet U) (h0 : 0 ∈ U)
    (hs : ∀ᵐ x ∂μ, q (p x) x ∈ U) (i : I) : conditionalMap μ p q i Uᶜ = 0 := by
  classical
  by_cases h : μ (p ⁻¹' {i}) = 0
  · simp [conditionalMap,h,h0]
  · have hh := conditionalMap_apply_mul (μ := μ) (p := p) hq i hU.compl
    have hz : μ (q i ⁻¹' Uᶜ ∩ p ⁻¹' {i}) = 0 := by
      apply measure_mono_null _ (mem_ae_iff.mp hs)
      rintro x ⟨hx,hi⟩
      have he : p x = i := hi
      change q (p x) x ∉ U
      rw [he]
      exact hx
    exact (mul_eq_zero.mp (hh.trans hz)).resolve_left h

theorem conditionalMap_mixture {p : ℝ → I} (hp : Measurable p) {q a : I → ℝ → ℝ}
    (hq : ∀ i, Measurable (q i)) (ha : ∀ i, Measurable (a i))
    (he : ∀ᵐ x ∂μ, a (p x) (q (p x) x) = x) {A : Set ℝ} (hA : MeasurableSet A) :
    μ A = ∫⁻ i, conditionalMap μ p q i (a i ⁻¹' A) ∂μ.map p := by
  rw [lintegral_fintype]
  simp_rw [Measure.map_apply hp (measurableSet_singleton _),mul_comm,
    conditionalMap_apply_mul hq _ (ha _ hA)]
  let B (i : I) := q i ⁻¹' (a i ⁻¹' A) ∩ p ⁻¹' {i}
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => hij ?_
    exact (show p x = i from hx.2).symm.trans (show p x = j from hy.2)
  have hm (i : I) : MeasurableSet (B i) := ((hq i) ((ha i) hA)).inter (hp (measurableSet_singleton _))
  change μ A = ∑ i, μ (B i)
  have hU : μ (⋃ i, B i) = ∑ i, μ (B i) := by rw [measure_iUnion hd hm,tsum_fintype]
  rw [← hU]
  apply measure_congr
  filter_upwards [he] with x hx
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨p x,by simpa [B,hx] using h⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hi' : p x = i := hi.2
    rw [← hx,hi']
    exact hi.1

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem conditionalMap_atom {p : ℝ → I} {q : I → ℝ → ℝ} (hq : ∀ i, Measurable (q i))
    {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    {l : ℝ → J} (hl : Measurable l) (i : I) (j : J) :
    atomMass μ p i * atomMass (conditionalMap μ p q i) l j =
      atomMass μ (fun x => (p x,l (q (p x) x))) (i,j) := by
  unfold atomMass
  rw [← ENNReal.toReal_mul,conditionalMap_apply_mul hq i (hl (measurableSet_singleton j))]
  have he : q i ⁻¹' (l ⁻¹' {j}) ∩ p ⁻¹' {i} = (fun x => (p x,l (q (p x) x))) ⁻¹' {(i,j)} := by
    ext x
    change (l (q i x) = j ∧ p x = i) ↔ (p x,l (q (p x) x)) = (i,j)
    rw [Prod.mk.injEq,and_comm]
    exact and_congr_right fun h => h ▸ Iff.rfl
  exact congrArg (fun A => (μ A).toReal) he

#print axioms Network.Source.conditionalMap_mixture
end Network.Source
