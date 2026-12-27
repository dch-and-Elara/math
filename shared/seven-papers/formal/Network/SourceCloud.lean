import Network.SourceZoom
import Network.SourceProgressions
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Group.Measure

namespace Network.Source
open MeasureTheory Filter Set ProbabilityTheory
open scoped _root_.Topology ENNReal

abbrev Row := Σ n : ℕ, Fin (n+1)

/-- Each row is an arithmetic progression. Its translate of a given
    null compactum carries no mass on the limiting compactum. -/
structure Cloud (ν : Measure ℝ) (A : Set ℝ) where
  point : Row → ℝ
  pos : ∀ i, 0 < point i
  small : ∀ i, point i ≤ 2 * (2⁻¹:ℝ)^i.1
  avoid : ∀ i, ∀ᵐ x ∂ν, point i + x ∉ A
  row : ∀ n, ∃ a r : ℝ, 0 < r ∧ ∀ i : Fin (n+1), point ⟨n,i⟩ = a + i.val*r

variable {A : Set ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem cloud_exists (ν : Measure ℝ) [IsProbabilityMeasure ν] (hc : IsCompact A)
    (hz : volume A = 0) : Nonempty (Cloud ν A) := by
  have h (n : ℕ) : ∃ a r : ℝ, 0 < r ∧ ∀ i : Fin (n+1),
      0 < a + i.val*r ∧ a + i.val*r ≤ 2 * (2⁻¹:ℝ)^n ∧
      ∀ᵐ x ∂ν, a + i.val*r + x ∉ A := by
    let b := (2⁻¹:ℝ)^n
    let r := b/(n+1:ℝ)
    have hb : 0 < b := by unfold b; positivity
    have hr : 0 < r := by unfold r; positivity
    have he (i : Fin (n+1)) : ∀ᵐ a : ℝ ∂volume, ∀ᵐ x ∂ν, a+i.val*r+x ∉ A := by
      apply (Measure.ae_ae_comm (p := fun a x : ℝ => a+i.val*r+x ∉ A)
        ((show Measurable (fun z : ℝ × ℝ => z.1+i.val*r+z.2) by fun_prop)
          hc.measurableSet.compl)).mpr
      refine Eventually.of_forall fun x => ?_
      simp_rw [add_assoc]
      rw [ae_iff]
      simp only [not_not]
      exact (measure_preimage_add_right volume (i.val*r+x) A).trans hz
    have hp := ae_all_iff.mpr he
    have hpos : volume (Ioo 0 b) ≠ 0 := by
      rw [Real.volume_Ioo,sub_zero]; exact (ENNReal.ofReal_pos.mpr hb).ne'
    have hw : ∃ a ∈ Ioo 0 b, ∀ i : Fin (n+1), ∀ᵐ x ∂ν, a+i.val*r+x ∉ A := by
      by_contra hn
      apply hpos
      refine measure_mono_null ?_ (ae_iff.mp hp)
      exact fun x hx h => hn ⟨x,hx,h⟩
    obtain ⟨a,ha,hg⟩ := hw
    refine ⟨a,r,hr,fun i => ⟨add_pos_of_pos_of_nonneg ha.1 (by positivity),?_,hg i⟩⟩
    have hi : (i.val:ℝ) ≤ n+1 := by exact_mod_cast i.isLt.le
    have hh := mul_le_mul_of_nonneg_right hi hr.le
    have ht : (n+1:ℝ)*r = b := mul_div_cancel₀ _ (by positivity)
    change a + i.val*r ≤ 2*b
    linarith [ha.2]
  choose a r hr h using h
  exact ⟨⟨fun i => a i.1 + i.2.val*r i.1,fun i => (h _ i.2).1,fun i => (h _ i.2).2.1,
    fun i => (h _ i.2).2.2,fun n => ⟨a n,r n,hr n,fun _ => rfl⟩⟩⟩

namespace Cloud
variable (C : Cloud ν A)
omit [IsProbabilityMeasure ν]

def shifts := insert (0:ℝ) (range C.point)

def head (N : ℕ) : Finset Row :=
  (Finset.range N).sigma fun n => (Finset.univ : Finset (Fin (n+1)))

theorem head_mem {N : ℕ} {i : Row} : i ∈ head N ↔ i.1 < N := by
  simp [head]

theorem head_card (N : ℕ) : (head N).card ≤ N*N := by
  rw [head,Finset.card_sigma]
  apply le_trans (Finset.sum_le_sum (g := fun _ => N) ?_)
  · simp
  · intro i hi
    simpa using (Finset.mem_range.mp hi : i < N)

theorem shrinking : Tendsto C.point cofinite (𝓝 0) := by
  have h : Tendsto (fun i : Row => i.1) cofinite atTop := by
    apply tendsto_atTop.2
    intro N
    change {i : Row | N ≤ i.1}ᶜ.Finite
    apply (head N).finite_toSet.subset
    exact fun i hi => head_mem.mpr (not_le.mp hi)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num)).comp h
  exact squeeze_zero (fun i => (C.pos i).le) C.small (by simpa using he.const_mul 2)

theorem compact : IsCompact C.shifts := C.shrinking.isCompact_insert_range_of_cofinite

noncomputable def offsets : Measure ℝ :=
  let e := (exists_surjective_nat Row).choose
  (geometricMeasure (⟨1/2,by constructor <;> norm_num⟩ : unitInterval)).map (C.point ∘ e)

instance offsets_prob : IsProbabilityMeasure C.offsets :=
  ⟨by simp only [offsets,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem offsets_ae : ∀ᵐ z ∂C.offsets, z ∈ range C.point := by
  dsimp only [offsets]
  rw [ae_map_iff (p := fun z => z ∈ range C.point) (measurable_of_countable _).aemeasurable (show MeasurableSet (range C.point) from
    (Set.countable_range _).measurableSet)]
  exact Eventually.of_forall fun _ => mem_range_self _

theorem point_pos (i : Row) : 0 < C.offsets {C.point i} := by
  let e := (exists_surjective_nat Row).choose
  obtain ⟨n,hn⟩ := (exists_surjective_nat Row).choose_spec i
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hp : p ≠ 0 := by intro h; exact absurd (congrArg Subtype.val h) (by norm_num [p])
  have hp' : p ≠ 1 := by intro h; exact absurd (congrArg Subtype.val h) (by norm_num [p])
  have hu := geometricMeasure_real_singleton_pos hp hp' n
  have hz : 0 < geometricMeasure p {n} := ENNReal.toReal_pos_iff.mp hu |>.1
  change 0 < (geometricMeasure p).map (C.point ∘ e) {C.point i}
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  exact hz.trans_le (measure_mono (singleton_subset_iff.mpr (by change C.point (e n) = _; rw [show e n = i from hn])))

end Cloud
#print axioms Network.Source.cloud_exists
#print axioms Network.Source.Cloud.point_pos
end Network.Source
