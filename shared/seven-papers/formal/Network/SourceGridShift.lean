import Network.SourceGrid

namespace Network.Source
open Set Finset MeasureTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X Y : Ω → ℝ}

theorem entropy_measure_preserving (h : MeasurePreserving X π μ)
    {U : Finset ℤ} {f : ℝ → ↥U} (hf : Measurable f) :
    entropy π (f ∘ X) = entropy μ f := by
  have he : atomMass π (f ∘ X) = atomMass μ f := by
    funext i
    exact congrArg ENNReal.toReal (h.measure_preimage (hf (measurableSet_singleton i)).nullMeasurableSet)
  unfold entropy
  rw [he]

/-- If two random variables differ by one of finitely many shifts up to
    two mesh widths, their grid entropies differ by at most log₂(8 |J|). -/
theorem grid_shift {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (ha : μ Aᶜ = 0) (hb : ν Bᶜ = 0)
    (hX : MeasurePreserving X π μ) (hY : MeasurePreserving Y π ν)
    {t W : ℝ} (ht : 0 < t) (hW : 1 ≤ W)
    (J : Finset ℝ) (hJ : (J.card:ℝ) ≤ W)
    (h : ∀ᵐ z ∂π, ∃ j ∈ J, |t*X z - t*Y z - j| ≤ 2) :
    gridEntropy μ t ≤ gridEntropy ν t + Real.logb 2 (8*W) := by
  classical
  obtain ⟨U,f,hf,he,hg⟩ := grid_model hA ha ht
  obtain ⟨V,g,hg',hi,hj⟩ := grid_model hB hb ht
  rw [hg,hj,← entropy_measure_preserving hX hf,← entropy_measure_preserving hY hg',
    Real.logb,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  let S := {z | X z ∈ A ∧ Y z ∈ B ∧ ∃ j ∈ J, |t*X z - t*Y z - j| ≤ 2}
  have hs : ∀ᵐ z ∂π, z ∈ S := (hX.quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂μ, x ∈ A from mem_ae_iff.mpr ha)).and
    ((hY.quasiMeasurePreserving.ae (show ∀ᵐ x ∂ν, x ∈ B from mem_ae_iff.mpr hb)).and h)
  apply entropy_overlap hs (hf.comp hX.measurable) (hg'.comp hY.measurable) (by linarith)
  intro i
  choose T hc hu using fun j : ℝ => floor_range ((i.val:ℝ)+j) 3 (by norm_num)
  let E := J.biUnion T
  let Z := Finset.univ.filter fun k : ↥U => k.val ∈ E
  have hZ : Z.card ≤ E.card := card_le_card_of_injOn Subtype.val
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => Subtype.ext h)
  refine ⟨Z,?_,?_⟩
  · have hx : (E.card:ℝ) ≤ ∑ j ∈ J, ((T j).card:ℝ) := by
      exact_mod_cast (show E.card ≤ ∑ j ∈ J, (T j).card from card_biUnion_le)
    have hy := hx.trans (sum_le_sum fun j _ => hc j)
    rw [sum_const,nsmul_eq_mul] at hy
    linarith [show (Z.card:ℝ) ≤ E.card by exact_mod_cast hZ]
  · rintro z ⟨hz,hz',j,hj',hd⟩ rfl
    apply mem_filter.mpr
    refine ⟨mem_univ _,mem_biUnion.mpr ⟨j,hj',?_⟩⟩
    rw [Function.comp_apply,he _ hz]
    apply hu
    rw [Function.comp_apply,hi _ hz',Real.dist_eq,abs_le]
    rw [abs_le] at hd
    constructor <;> linarith [Int.floor_le (t*Y z),Int.lt_floor_add_one (t*Y z)]

#print axioms Network.Source.grid_shift
end Network.Source
