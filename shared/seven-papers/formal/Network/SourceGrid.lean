import Network.SourceAssouad
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

namespace Network
open MeasureTheory Filter Finset
open scoped _root_.Topology

/-- Uniform grid of mesh 1/t, with the usual integer floor, including negative inputs. -/
noncomputable def gridEntropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∑' z : ℤ, Real.negMulLog (atomMass μ (fun x => ⌊t*x⌋) z)) / Real.log 2

def HasInformationDimension (μ : Measure ℝ) (a : ℝ) : Prop :=
  Tendsto (fun t : ℝ => gridEntropy μ t / Real.logb 2 t) atTop (𝓝 a)

variable {K : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

namespace Source

theorem floor_range (y R : ℝ) (hR : 0 ≤ R) :
    ∃ U : Finset ℤ, (U.card : ℝ) ≤ 2*R+2 ∧ ∀ x : ℝ, dist x y ≤ R → ⌊x⌋ ∈ U := by
  refine ⟨Icc ⌊y-R⌋ ⌊y+R⌋,?_,fun x hx => ?_⟩
  · have hh := Int.floor_mono (show y-R ≤ y+R by linarith)
    have he := Int.card_Icc_of_le _ _ (show ⌊y-R⌋ ≤ ⌊y+R⌋ + 1 by omega)
    have he' := congrArg (fun z : ℤ => (z : ℝ)) he
    push_cast at he'
    linarith [Int.floor_le (y+R),Int.lt_floor_add_one (y-R)]
  · rw [Real.dist_eq,abs_le] at hx
    exact mem_Icc.mpr ⟨Int.floor_mono (by linarith),Int.floor_mono (by linarith)⟩

omit [IsProbabilityMeasure μ] in
/-- Restrict the sum over all integers exactly to a finite set. -/
theorem grid_model (hK : IsCompact K) (hμ : μ Kᶜ = 0) {t : ℝ} (ht : 0 < t) :
    ∃ (U : Finset ℤ) (f : ℝ → ↥U), Measurable f ∧
      (∀ x ∈ K, (f x).val = ⌊t*x⌋) ∧ gridEntropy μ t = entropy μ f / Real.log 2 := by
  classical
  obtain ⟨R,hR,hb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨U,_,hc⟩ := floor_range 0 (t*R) (by positivity)
  let g := fun x : ℝ => ⌊t*x⌋
  have h0 : (0 : ℤ) ∈ U := by simpa using hc 0 (by simp; positivity)
  let z (i : ℤ) : ↥U := if h : i ∈ U then ⟨i,h⟩ else ⟨0,h0⟩
  let f := z ∘ g
  have hf : Measurable f := (measurable_of_countable z).comp
    ((measurable_const.mul measurable_id).floor)
  have hmem (x : ℝ) (hx : x ∈ K) : g x ∈ U := by
    apply hc
    rw [dist_zero_right,norm_mul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hb _ hx) ht.le
  have he (x : ℝ) (hx : x ∈ K) : (f x).val = g x := by simp [f,z,hmem x hx]
  have ha : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  refine ⟨U,f,hf,he,?_⟩
  unfold gridEntropy entropy shannon
  congr 1
  rw [tsum_eq_sum (s := U),← U.sum_attach,attach_eq_univ]
  · apply sum_congr rfl
    intro i _
    congr 1
    unfold atomMass
    congr 1
    apply measure_congr
    filter_upwards [ha] with x hx
    change g x = i.val ↔ f x = i
    rw [← he x hx,Subtype.val_inj]
  · intro i hi
    have hh : μ (g ⁻¹' {i}) = 0 := by
      apply measure_mono_null _ hμ
      intro x hx h
      exact hi ((show g x = i from hx) ▸ hmem x h)
    change Real.negMulLog (μ (g ⁻¹' {i})).toReal = 0
    simp [hh]

end Source

variable (T : SeparatedPartitions K)

theorem grid_le_partition (hK : IsCompact K) (hμ : μ Kᶜ = 0) {t : ℝ} (ht : 0 < t)
    (j : ℕ) {D : ℝ} (hD : t*T.lambda^j ≤ D) :
    gridEntropy μ t ≤ partitionEntropy T μ j + Real.logb 2 (2*(D*T.diameter)+2) := by
  classical
  obtain ⟨U,f,hf,he,hgrid⟩ := Source.grid_model hK hμ ht
  have hd := T.diameter_nonneg
  have hl := T.lambda_pos
  have hD' := (mul_pos ht (pow_pos hl j)).trans_le hD
  have hr : 0 ≤ D * T.diameter := by positivity
  have hc (i : Fin (T.size j)) : ∃ V : Finset ↥U, (V.card : ℝ) ≤ 2*(D*T.diameter)+2 ∧
      ∀ x ∈ K, T.label j x = i → f x ∈ V := by
    by_cases h : ∃ y ∈ K, T.label j y = i
    · obtain ⟨y,hy,hi⟩ := h
      obtain ⟨W,hW,hc⟩ := Source.floor_range (t*y) _ hr
      let V := univ.filter (fun a : ↥U => a.val ∈ W)
      have hv : V.card ≤ W.card := card_le_card_of_injOn Subtype.val
        (fun _ hx => (mem_filter.mp hx).2) Subtype.val_injective.injOn
      refine ⟨V,(Nat.cast_le.mpr hv).trans hW,fun x hx hx' => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [he x hx]
      apply hc
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ht,← Real.dist_eq]
      refine (mul_le_mul_of_nonneg_left (T.diam_bound j x y hx hy (hx'.trans hi.symm)) ht.le).trans ?_
      rw [mul_comm T.diameter,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD hd
    · exact ⟨∅,by simp; linarith,fun x hx hx' => (h ⟨x,hx,hx'⟩).elim⟩
  rw [hgrid]
  unfold partitionEntropy shannonBits Real.logb
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Source.entropy_overlap
    (mem_ae_iff.mpr hμ : ∀ᵐ x ∂μ, x ∈ K) hf (T.measurable_label j) (by linarith) hc)
    (Real.log_pos (by norm_num)).le

theorem partition_le_grid (hK : IsCompact K) (hμ : μ Kᶜ = 0) {t : ℝ} (ht : 0 < t)
    (j : ℕ) (hgap : 1 ≤ t*atomGap T j) :
    partitionEntropy T μ j ≤ gridEntropy μ t := by
  classical
  obtain ⟨U,f,hf,he,hgrid⟩ := Source.grid_model hK hμ ht
  let z (a : ↥U) : Fin (T.size j) :=
    if h : ∃ y ∈ K, f y = a then T.label j (Classical.choose h) else T.label j 0
  have ha : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  have hh : ∀ᵐ x ∂μ, z (f x) = T.label j x := by
    filter_upwards [ha] with x hx
    have h : ∃ y ∈ K, f y = f x := ⟨x,hx,rfl⟩
    rw [show z (f x) = T.label j (Classical.choose h) from dite_eq_left h]
    let y := Classical.choose h
    have hy : y ∈ K := (Classical.choose_spec h).1
    have heq : ⌊t*y⌋ = ⌊t*x⌋ := (he y hy).symm.trans
      ((congrArg Subtype.val (Classical.choose_spec h).2).trans (he x hx))
    have hy1 := Int.floor_le (t*y)
    have hy2 := Int.lt_floor_add_one (t*y)
    rw [heq] at hy1 hy2
    by_contra hn
    have hle : 1 ≤ t*dist y x := hgap.trans (mul_le_mul_of_nonneg_left
      (T.gap_bound j y x hy hx hn) ht.le)
    rw [Real.dist_eq,← abs_of_pos ht,← abs_mul,mul_sub] at hle
    exact hle.not_gt (abs_lt.mpr (by constructor <;> linarith [Int.floor_le (t*x),Int.lt_floor_add_one (t*x)]))
  rw [hgrid]
  exact div_le_div_of_nonneg_right (Source.entropy_map hf z hh) (Real.log_pos (by norm_num)).le

#print axioms Network.grid_le_partition
#print axioms Network.partition_le_grid
end Network
