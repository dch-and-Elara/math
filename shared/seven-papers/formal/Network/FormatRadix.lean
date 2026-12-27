import Network.FormatEntropy

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Multiplying the number of binary levels amounts to a regrouping of the
    actual prefix variables, with identical cell probabilities. -/
theorem formatPrefixEntropy_pow (m j : ℕ) :
    formatPrefixEntropy μ (2^m) j = formatPrefixEntropy μ 2 (m*j) := by
  have hcard : (2^m)^j = 2^(m*j) := (pow_mul ..).symm
  let e := finCongr hcard
  have hm (x : ℝ) : e (formatPrefix (2^m) j x) = formatPrefix 2 (m*j) x := by
    apply Fin.ext
    change prefixIndex (2^m) j x = prefixIndex 2 (m*j) x
    unfold prefixIndex
    rw [hcard, Nat.cast_pow, ← pow_mul]
  have hp (i : Fin ((2^m)^j)) :
      atomMass μ (formatPrefix (2^m) j) i =
        atomMass μ (formatPrefix 2 (m*j)) (e i) := by
    unfold atomMass
    congr 2
    ext x
    change formatPrefix (2^m) j x = i ↔ formatPrefix 2 (m*j) x = e i
    rw [← hm]
    exact e.injective.eq_iff.symm
  unfold formatPrefixEntropy shannonBits shannon
  congr 1
  exact Fintype.sum_equiv e _ _ fun i => congrArg Real.negMulLog (hp i)

theorem formatPrefixUpper_bounds (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    0 ≤ formatPrefixUpperDimension μ 2 ∧ formatPrefixUpperDimension μ 2 ≤ 1 := by
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have h (j : ℕ) : 0 ≤ formatPrefixEntropy μ 2 j ∧ formatPrefixEntropy μ 2 j ≤ j := by
    induction j with
    | zero => simp [formatPrefixEntropy_zero]
    | succ j ih =>
      have hi := formatPrefix_entropy_increment μ hμ 2 j
      simp only [Nat.cast_ofNat, hlog] at hi
      push_cast
      constructor <;> linarith [ih.1, ih.2, hi.1, hi.2]
  let u (j : ℕ) := formatPrefixEntropy μ 2 j / ((j : ℝ)*Real.logb 2 (2 : ℕ))
  have hb (j : ℕ) : 0 ≤ u j ∧ u j ≤ 1 := by
    change 0 ≤ formatPrefixEntropy μ 2 j / ((j : ℝ)*Real.logb 2 (2 : ℝ)) ∧
      formatPrefixEntropy μ 2 j / ((j : ℝ)*Real.logb 2 (2 : ℝ)) ≤ 1
    rw [hlog, mul_one]
    constructor
    · exact div_nonneg (h j).1 (Nat.cast_nonneg _)
    · by_cases hj : j = 0
      · simp [hj]
      · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hj : (0 : ℝ) < j)).mpr
          (by simpa using (h j).2)
  change 0 ≤ limsup u atTop ∧ limsup u atTop ≤ 1
  have ha : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of ⟨1, fun j => (hb j).2⟩
  have hc := isCoboundedUnder_le_of_le (atTop : Filter ℕ) (fun j => (hb j).1)
  exact ⟨le_limsup_of_le ha (fun z hz => hz.exists.elim fun j hj => (hb j).1.trans hj),
    limsup_le_of_le hc (Eventually.of_forall fun j => (hb j).2)⟩

theorem formatPrefixEntropy_dyadic_bounds (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (j : ℕ) :
    0 ≤ formatPrefixEntropy μ 2 j ∧ formatPrefixEntropy μ 2 j ≤ j := by
  induction j with
  | zero => simp [formatPrefixEntropy_zero]
  | succ j ih =>
    have hi := formatPrefix_entropy_increment μ hμ 2 j
    simp only [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hi
    push_cast
    constructor <;> linarith [ih.1, ih.2, hi.1, hi.2]

theorem formatPrefixUpper_pow_le (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {m : ℕ} (hm : 0 < m) :
    formatPrefixUpperDimension μ (2^m) ≤ formatPrefixUpperDimension μ 2 := by
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  let u (j : ℕ) := formatPrefixEntropy μ 2 j / ((j : ℝ)*Real.logb 2 (2 : ℕ))
  have he :
      (fun j : ℕ => formatPrefixEntropy μ (2^m) j / ((j : ℝ)*Real.logb 2 ((2^m : ℕ) : ℝ))) =
        u ∘ (m * ·) := by
    funext j
    simp only [formatPrefixEntropy_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, hlog,
      mul_one, u, Function.comp_apply, Nat.cast_mul, mul_comm]
  have h (j : ℕ) : 0 ≤ formatPrefixEntropy μ 2 j ∧ formatPrefixEntropy μ 2 j ≤ j := by
    induction j with
    | zero => simp [formatPrefixEntropy_zero]
    | succ j ih =>
      have hi := formatPrefix_entropy_increment μ hμ 2 j
      simp only [Nat.cast_ofNat, hlog] at hi
      push_cast
      constructor <;> linarith [ih.1, ih.2, hi.1, hi.2]
  have hu (j : ℕ) : 0 ≤ u j ∧ u j ≤ 1 := by
    change 0 ≤ formatPrefixEntropy μ 2 j / ((j : ℝ)*Real.logb 2 (2 : ℝ)) ∧
      formatPrefixEntropy μ 2 j / ((j : ℝ)*Real.logb 2 (2 : ℝ)) ≤ 1
    rw [hlog, mul_one]
    constructor
    · exact div_nonneg (h j).1 (Nat.cast_nonneg _)
    · by_cases hj : j = 0
      · simp [hj]
      · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hj : (0 : ℝ) < j)).mpr
          (by simpa using (h j).2)
  unfold formatPrefixUpperDimension
  rw [he]
  have hT : Tendsto (m * ·) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ hm) tendsto_id
  exact hT.limsup_comp_le_limsup
    (isCoboundedUnder_le_of_le _ (fun j => (hu j).1))
    (Filter.isBoundedUnder_of ⟨(1 : ℝ), fun j => (hu j).2⟩)

#print axioms Network.formatPrefixEntropy_pow
#print axioms Network.formatPrefixUpper_pow_le

end Network
