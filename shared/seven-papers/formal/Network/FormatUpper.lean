import Network.FormatRates
import Network.FormatRadix
import Network.FormatIndex

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s ℓ c : ℕ} {S : SideInfo s}

/-- The growing-block achievability theorem in dyadic prefix entropy units.
    It preserves the upper limit in the entropy ratio. -/
theorem format_dyadic_achievable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (hℓ : 0 < ℓ)
    (base : IndexBinary S ℓ c) (hbase : IndexExact univ base) {R : ℝ}
    (hR : formatPrefixUpperDimension μ 2 * (c/(ℓ : ℝ)) < R) :
    R ∈ FormatIndexRMSLimits S μ := by
  let α := formatPrefixUpperDimension μ 2
  let β := (c : ℝ)/ℓ
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hα : 0 ≤ α := (formatPrefixUpper_bounds μ hμ).1
  have hR' : 0 < R := (mul_nonneg hα hβ).trans_lt hR
  let g := R - α*β
  have hg : 0 < g := sub_pos.mpr hR
  let a := α + g/(2*(β+1))
  have ha : α < a := lt_add_of_pos_right _ (div_pos hg (by positivity))
  have hgap : 0 < R - β*a := by
    have h₁ : β/(2*(β+1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h₂ := mul_lt_mul_of_pos_right h₁ hg
    dsimp [a, g] at *
    rw [div_mul_eq_mul_div] at h₂
    have hm : β * (α + (R - α * β) / (2 * (β + 1))) =
        α*β + β*(R - α*β)/(2*(β+1)) := by ring
    rw [hm]
    linarith
  obtain ⟨h, hbig⟩ := exists_nat_gt (max 0 ((β*(2*a+1)+s)/(R-β*a)))
  have hh : 0 < h := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hbig)
  have hbits := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hbig)
  let B : ℕ := 2^(h+2)
  have : NeZero B := ⟨pow_ne_zero _ (by decide)⟩
  have hB4 : (4 : ℝ) ≤ B := by
    have hc : 2^2 ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hc
  have hB : 1 < B := by
    have : (1 : ℝ) < B := (by norm_num : (1 : ℝ) < 4).trans_le hB4
    exact_mod_cast this
  have hsep : ((2^h : ℕ) : ℝ)/(1-(B : ℝ)⁻¹)*(B : ℝ)⁻¹ ≤ 1/2 := by
    have hρ : (B : ℝ)⁻¹ ≤ 1/4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hB4
    have hpos : 0 < 1-(B : ℝ)⁻¹ := by linarith
    have hBr : (B : ℝ) = 4 * ((2^h : ℕ) : ℝ) := by
      dsimp [B]
      push_cast
      rw [pow_add]
      ring
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).mpr
    have hProd : ((2^h : ℕ) : ℝ) * (B : ℝ)⁻¹ = 1/4 := by
      rw [hBr]
      field_simp
    rw [hProd]
    linarith
  have hlog : Real.logb 2 (B : ℝ) = h+2 := by
    dsimp [B]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_cast
  apply format_prefix_achievable μ hμ hB hh hℓ hsep base hbase
    (ε := 1) ((formatPrefixUpper_pow_le μ hμ (show 0 < h+2 by omega)).trans_lt ha) zero_lt_one hR'
  rw [hlog]
  change β*(a*((h : ℝ)+2)+1)+s < R*h
  nlinarith only [hbits]

/-- The upper-dimension-scaled binary zero-error closed rate set is achievable
    for mean-square reconstruction by the actual compact-source codes. -/
theorem format_dyadic_achievable_closed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (fun r => formatPrefixUpperDimension μ 2 * r) '' IndexBinaryRegion S ⊆
      FormatIndexRMSRegion S μ := by
  let α := formatPrefixUpperDimension μ 2
  have hf : Continuous (fun r : ℝ => α*r) := continuous_const.mul continuous_id
  apply Subset.trans (image_closure_subset_closure_image hf)
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨r, ⟨d,b,hd,f,hex,rfl⟩,rfl⟩
  have hT : Tendsto (fun j : ℕ => α * (b/(d : ℝ)) + 1/((j : ℝ)+1))
      atTop (𝓝 (α*(b/(d : ℝ)))) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (α*(b/(d : ℝ)))
  apply mem_closure_of_tendsto hT
  exact Eventually.of_forall fun j => format_dyadic_achievable μ hμ hd f hex
    (lt_add_of_pos_right _ (by positivity))

#print axioms Network.format_dyadic_achievable
#print axioms Network.format_dyadic_achievable_closed

end Network
