import Network.SourceLink

namespace Network.Source
open MeasureTheory Filter
open scoped ENNReal _root_.Topology

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {d b : ℕ}

/-- Below sliding dimension, every sufficiently long length has a window forcing
    exponential gain unless the actual Fano penalty exceeds a linear threshold.
    Window selection is independent of block width, code, and gains. -/
theorem exponential_gain (hμ : μ Kᶜ = 0) {β : ℝ} (hb : 0 < β)
    (hβ : β < slidingDimension T μ hμ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∃ l : ℕ,
      ∀ {d b : ℕ}, 0 < d → (b : ℝ)/d ≤ β →
      ∀ {E : Block d → Block b} {D : Block b → Block d} {u v : NNReal},
      LipschitzWith u E → LipschitzWith v D → 0 < v →
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        ENNReal.ofReal p ≤ ENNReal.ofReal ((4 / atomGap T (l+m))^2) * linkMSE μ (D ∘ E) ∧
        (binaryEntropy p + p * m * Real.logb 2 T.branching ≤ β * (δ * m) →
          (2:ℝ)^(δ*m) - T.lambda^m ≤ wireConstant T * u * v) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hβ
  let δ := ((a - β)*windowScaleBits T)/(2*β)
  have hw := windowScaleBits_pos T
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr ha) hw) (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(slidingDimension_tendsto T μ hμ).eventually (lt_mem_nhds ha'),
    eventually_gt_atTop 0] with m hm hm'
  have h : a * (m * windowScaleBits T) < maximalWindowEntropy T μ m :=
    (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hm') hw)).mp hm
  obtain ⟨l,hl⟩ := exists_lt_of_lt_ciSup h
  refine ⟨l,?_⟩
  intro d b hd hbd E D u v hE hD hv
  obtain ⟨Q,w,f,hQ,hQ',_,hp,hp',he,hbound⟩ := single_link_window T hμ l m hd hE hD hv
  refine ⟨_,hp,hp',he,?_⟩
  intro herr
  let A := 1 + wireConstant T * u * v * (1/T.lambda)^m
  have hA : 1 ≤ A := le_trans (by exact_mod_cast hQ) hQ'
  have hlog : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) hA
  have heq : 2 * β * (δ * m) = (a - β) * (m * windowScaleBits T) := by
    unfold δ
    field_simp
  have hle : δ*m + m*windowScaleBits T ≤ Real.logb 2 A := by
    apply le_of_mul_le_mul_left _ hb
    have hh := mul_le_mul_of_nonneg_right hbd hlog
    dsimp only [A] at *
    linarith
  have hx := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le hA)).mp hle
  have ht := T.lambda_pos
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),windowScaleBits,← Real.logb_pow,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hx
  dsimp only [A] at hx
  rw [one_div,inv_pow] at hx
  have hpow := pow_pos ht m
  field_simp at hx
  linarith

#print axioms Network.Source.exponential_gain
end Network.Source
