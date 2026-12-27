import Network.SourceCantor
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Support

namespace Network.Cantor
open MeasureTheory Set Filter
open scoped ENNReal _root_.Topology

noncomputable def fair : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure fair := by
  constructor
  simp [fair,Measure.count_apply_finite _ (finite_univ),ENNReal.inv_mul_cancel]

@[simp] theorem fair_mass (i : Fin 2) : fair {i} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fair]

noncomputable def law (r : ℝ) (ν : ℕ → Measure (Fin 2)) : Measure ℝ :=
  (Measure.infinitePi ν).map (point r)

noncomputable def fairLaw (r : ℝ) := law r (fun _ => fair)

variable {r : ℝ} (hr : 0 < r) (hu : r < 1/2) (ν : ℕ → Measure (Fin 2))
    [∀ i, IsProbabilityMeasure (ν i)]

include hr hu in
theorem probability : IsProbabilityMeasure (law r ν) :=
  ⟨by rw [law, Measure.map_apply (continuous_point hr (by linarith)).measurable MeasurableSet.univ]
      simp⟩

omit [∀ i, IsProbabilityMeasure (ν i)] in
include hr hu in
theorem supported : law r ν (carrier r)ᶜ = 0 := by
  rw [law,Measure.map_apply (continuous_point hr (by linarith)).measurable
    (compact hr (by linarith)).measurableSet.compl]
  simp [carrier]

noncomputable def labelIso (j : ℕ) : (Fin j → Fin 2) ≃ Fin ((tree hr hu).size j) :=
  SourceDigits.prefixEquiv 2 j

theorem tree_iso (x : Bits) (j : ℕ) :
    (tree hr hu).label j (point r x) = labelIso hr hu j (fun i => x i.val) :=
  tree_label hr hu x j

theorem cylinder_mass (j : ℕ) (v : Fin j → Fin 2) :
    law r ν ((tree hr hu).label j ⁻¹' {labelIso hr hu j v}) =
      ∏ k : Fin j, ν k.val {v k} := by
  let z : Bits := fun k => if h : k < j then v ⟨k,h⟩ else 0
  have he : point r ⁻¹' ((tree hr hu).label j ⁻¹' {labelIso hr hu j v}) =
      Set.pi (↑(Finset.range j)) (fun k => {z k}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,tree_iso,Equiv.apply_eq_iff_eq,
      Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    exact ⟨fun h k hk => (congrFun h ⟨k,hk⟩).trans (by simp [z,hk]),
      fun h => funext fun i => (h _ i.isLt).trans (by simp [z,i.isLt])⟩
  rw [law,Measure.map_apply (continuous_point hr (by linarith)).measurable
    ((tree hr hu).measurable_label j (measurableSet_singleton _)),he,
    Measure.infinitePi_pi ν (fun _ _ => measurableSet_singleton _),
    ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun k _ => by simp [z,k.isLt]

include hr hu in
theorem full_support (hp : ∀ i a, 0 < ν i {a}) :
    (law r ν).support = carrier r := by
  apply Set.Subset.antisymm
  · exact Measure.support_subset_of_isClosed (compact hr (by linarith)).isClosed
      (mem_ae_iff.mpr (supported hr hu ν))
  · rintro _ ⟨x,rfl⟩
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le
      (by linarith : r < 1)).eventually (gt_mem_nhds hε)).exists
    let v := fun i : Fin j => x i.val
    have h := cylinder_mass hr hu ν j v
    have hpos : 0 < ∏ k : Fin j, ν k.val {v k} :=
      pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => (hp k.val (v k)).ne')
    have hm := hpos.trans_eq h.symm
    refine hm.trans_le (measure_mono_ae ?_)
    have ha : ∀ᵐ z ∂law r ν, z ∈ carrier r := mem_ae_iff.mpr (supported hr hu ν)
    filter_upwards [ha] with y hy
    rintro he
    obtain ⟨w,rfl⟩ := hy
    change (tree hr hu).label j (point r w) = labelIso hr hu j v at he
    rw [tree_iso,Equiv.apply_eq_iff_eq] at he
    exact hball ((point_prefix hr (by linarith) (j := j) (x := w) (y := x)
      (fun k hk => congrFun he ⟨k,hk⟩)).trans_lt hj)

theorem fair_cylinder (j : ℕ) (i : Fin ((tree hr hu).size j)) :
    fairLaw r ((tree hr hu).label j ⁻¹' {i}) = ((2:ℝ≥0∞)⁻¹)^j := by
  obtain ⟨v,hv⟩ := (labelIso hr hu j).surjective i
  subst i
  simpa [fairLaw] using cylinder_mass hr hu (fun _ => fair) j v

theorem fair_entropy (j : ℕ) : partitionEntropy (tree hr hu) (fairLaw r) j = j := by
  let _ : IsProbabilityMeasure (fairLaw r) := probability hr hu (fun _ => fair)
  let p := atomMass (fairLaw r) ((tree hr hu).label j)
  have h (i : Fin ((tree hr hu).size j)) : p i = ((2 : ℝ)⁻¹)^j := by
    simp [p,atomMass,fair_cylinder hr hu]
  have hp : ∑ i, p i = 1 := atomMass_sum _ ((tree hr hu).measurable_label j)
  have he (i) : Real.negMulLog (p i) = p i * (j * Real.log 2) := by
    simp only [Real.negMulLog_eq_neg,h i,Real.log_pow,Real.log_inv]
    ring
  change (∑ i, Real.negMulLog (p i)) / Real.log 2 = _
  simp_rw [he]
  rw [← Finset.sum_mul,hp,one_mul,mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

#print axioms Network.Cantor.fair_entropy
#print axioms Network.Cantor.full_support
end Network.Cantor
