import Network.SourceSplit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Network.Source
open MeasureTheory Set
open scoped ENNReal

variable {A B : Set ℝ} {p : ℝ}

noncomputable def membershipBit (A : Set ℝ) (x : ℝ) : Fin 2 := by
  classical
  exact if x ∈ A then 0 else 1

theorem membership_zero {x : ℝ} : membershipBit A x = 0 ↔ x ∈ A := by
  classical
  simp [membershipBit]

theorem separated_split (hA : IsCompact A) (hB : IsCompact B)
    (hne : A.Nonempty) (hne' : B.Nonempty) (hd : Disjoint A B) :
    ∃ γ, Split (A ∪ B) A (membershipBit A) γ := by
  classical
  obtain ⟨z,hz,hmin⟩ := (hA.prod hB).exists_isMinOn (hne.prod hne')
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨dist z.1 z.2,subset_union_left,hne,?_,fun _ _ h => membership_zero.mp h,?_,?_⟩
  · exact Measurable.ite hA.measurableSet measurable_const measurable_const
  · intro x hx y hy hne
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact (hne ((membership_zero.mpr hx).trans (membership_zero.mpr hy).symm)).elim
    · exact hmin (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)
    · rw [dist_comm x y]
      exact hmin (show (y,x) ∈ A ×ˢ B from ⟨hy,hx⟩)
    · have hu := disjoint_left.mp hd
      exact (hne (by simp [membershipBit,show x ∉ A from fun h => hu h hx,
        show y ∉ A from fun h => hu h hy])).elim
  · exact dist_pos.mpr (fun h => disjoint_left.mp hd (h ▸ hz.1) hz.2)

noncomputable def mix (p : ℝ) (ν τ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-p) • ν + ENNReal.ofReal p • τ

lemma positive_support (ν : Measure ℝ) {u : ℝ≥0∞} (hu : 0 < u) :
    (u • ν).support = ν.support := by
  ext x
  simp only [Measure.mem_support_iff_forall,smul_apply,smul_eq_mul]
  exact ⟨fun h U hU => pos_of_mul_pos_right (h U hU) zero_le,
    fun h U hU => ENNReal.mul_pos hu.ne' (h U hU).ne'⟩

theorem mix_spec {ν τ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hν : ν.support = A) (hτ : τ.support = B) (hd : Disjoint A B)
    (hp : 0 < p) (hp' : p < 1) :
    IsProbabilityMeasure (mix p ν τ) ∧ (mix p ν τ).support = A ∪ B ∧
    atomMass (mix p ν τ) (membershipBit A) 0 = 1-p ∧
    atomMass (mix p ν τ) (membershipBit A) 1 = p := by
  have hq := sub_pos.mpr hp'
  have hm : IsProbabilityMeasure (mix p ν τ) := by
    constructor
    simp [mix,← ENNReal.ofReal_add hq.le hp.le]
  have hA : MeasurableSet A := hν ▸ ν.isClosed_support.measurableSet
  have ha : ν A = 1 := (prob_compl_eq_zero_iff hA).mp (by rw [← hν]; exact ν.measure_compl_support)
  have hb : τ A = 0 := measure_mono_null (show A ⊆ Bᶜ from fun _ h => disjoint_left.mp hd h)
    (by rw [← hτ]; exact τ.measure_compl_support)
  have hmass : atomMass (mix p ν τ) (membershipBit A) 0 = 1-p := by
    have he : membershipBit A ⁻¹' {0} = A := Set.ext fun _ => membership_zero
    simp [atomMass,he,mix,ha,hb,ENNReal.toReal_ofReal hq.le]
  refine ⟨hm,?_,hmass,?_⟩
  · rw [mix,Measure.support_add,positive_support ν (ENNReal.ofReal_pos.mpr hq),
      positive_support τ (ENNReal.ofReal_pos.mpr hp),hν,hτ]
  · have hh := atomMass_sum (mix p ν τ) (show Measurable (membershipBit A) from by
      classical
      exact Measurable.ite hA measurable_const measurable_const)
    rw [Fin.sum_univ_two,hmass] at hh
    linarith

noncomputable def intervalUniform (l u : ℝ) : Measure ℝ :=
  (volume (Icc l u))⁻¹ • volume.restrict (Icc l u)

theorem interval_spec {l u : ℝ} (h : l < u) :
    IsProbabilityMeasure (intervalUniform l u) ∧ (intervalUniform l u).support = Icc l u := by
  have hn : volume (Icc l u) ≠ 0 := by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr h)).ne'
  have ht : volume (Icc l u) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  constructor
  · constructor
    rw [intervalUniform,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel hn ht]
  · rw [intervalUniform,positive_support _ (ENNReal.inv_pos.mpr ht)]
    apply Set.Subset.antisymm
    · simpa [isClosed_Icc.closure_eq,Measure.support_eq_univ] using
        (Measure.support_restrict_subset (μ := volume) (s := Icc l u))
    have hi : Ioo l u ⊆ (volume.restrict (Icc l u)).support := by
      simpa [interior_Icc,Measure.support_eq_univ] using (Measure.interior_inter_support (μ := volume) (s := Icc l u))
    simpa [closure_Ioo h.ne] using closure_minimal hi Measure.isClosed_support

#print axioms Network.Source.separated_split
#print axioms Network.Source.mix_spec
#print axioms Network.Source.interval_spec
end Network.Source
