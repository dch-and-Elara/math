import Network.FanoLinear
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Real

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {u : ℕ}

/-- The dimensions of intrinsic source vectors can differ between receivers. -/
structure FormatHeterogeneousLinear (S : SideInfo u) (d : Fin u → ℕ) (b : ℕ) where
  send : ((i : Fin u) → Block (d i)) →ₗ[ℝ] Block b
  receive : (i : Fin u) → Block b × ((j : S i) → Block (d j)) →ₗ[ℝ] Block (d i)

def FormatHeterogeneousExact {S : SideInfo u} {d : Fin u → ℕ} {b : ℕ}
    (f : FormatHeterogeneousLinear S d b) : Prop :=
  ∀ x i, f.receive i (f.send x, fun j => x j) = x i

/-- Restrict an already established linear diagram to equal smaller width. -/
theorem format_linear_restrict_equal {S : SideInfo u} {d : Fin u → ℕ} {a b : ℕ}
    (ha : ∀ i, a ≤ d i) (f : FormatHeterogeneousLinear S d b)
    (hf : FormatHeterogeneousExact f) :
    ∃ g : GraphLinearIndexCode S a b, GraphLinearExact g := by
  let inc (i : Fin u) : Block a →ₗ[ℝ] Block (d i) :=
    LinearMap.pi fun k => if h : k.val < a then LinearMap.proj ⟨k.val, h⟩ else 0
  let out (i : Fin u) : Block (d i) →ₗ[ℝ] Block a :=
    LinearMap.pi fun k => LinearMap.proj (Fin.castLE (ha i) k)
  let A : (Fin u → Block a) →ₗ[ℝ] ((i : Fin u) → Block (d i)) :=
    LinearMap.pi fun i => (inc i).comp (LinearMap.proj i)
  let side (i : Fin u) : ((j : S i) → Block a) →ₗ[ℝ] ((j : S i) → Block (d j)) :=
    LinearMap.pi fun j => (inc j).comp (LinearMap.proj j)
  let g : GraphLinearIndexCode S a b :=
    ⟨f.send.comp A, fun i => (out i).comp ((f.receive i).comp
      ((LinearMap.fst ℝ _ _).prod ((side i).comp (LinearMap.snd ℝ _ _))))⟩
  refine ⟨g, fun x i => ?_⟩
  change out i (f.receive i (f.send (A x), fun j => A x j)) = x i
  rw [hf (A x) i]
  funext k
  simp [A, inc, out, k.isLt]

/-- Any countable type mask with nonzero success has a width constraint. A
    countable union of null conditional-success sets contributes no success. -/
theorem format_success_escapes_masks {Ω M : Type*} [MeasurableSpace Ω] [Countable M]
    (μ : Measure Ω) (mask : Ω → M) (S : Set Ω) (B : M → Prop)
    (h : ∀ m, B m → μ (S ∩ mask ⁻¹' {m}) = 0) :
    μ S ≤ μ {x | ¬ B (mask x)} := by
  classical
  have hz (m : M) : μ (if B m then S ∩ mask ⁻¹' {m} else ∅) = 0 := by
    by_cases hm : B m
    · simpa [hm] using h m hm
    · simp [hm]
  have hs : S ⊆ {x | ¬ B (mask x)} ∪ ⋃ m, (if B m then S ∩ mask ⁻¹' {m} else ∅) := by
    intro x hx
    by_cases hb : B (mask x)
    · exact Or.inr (mem_iUnion.mpr ⟨mask x, by simp [hb, hx]⟩)
    · exact Or.inl hb
  calc
    μ S ≤ μ ({x | ¬ B (mask x)} ∪ ⋃ m, (if B m then S ∩ mask ⁻¹' {m} else ∅)) := measure_mono hs
    _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [measure_iUnion_null hz, add_zero])

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower tail for a block of intrinsic dimensions, with a bound uniform in
    the number of symbols. The coordinates within a vector symbol need not
    be independent. -/
theorem format_dimension_lower_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin n → Ω → ℝ) (m s r : ℝ) (hr : r ≤ s)
    (hindep : iIndepFun X μ) (hm : ∀ k, AEMeasurable (X k) μ)
    (hX : ∀ k, ∀ᵐ x ∂μ, X k x ∈ Icc 0 m) (hmean : ∀ k, ∫ x, X k x ∂μ = s) :
    μ.real {x | ∑ k, X k x < r * n} ≤
      Real.exp (-((s - r) * n)^2 / (2 * n * ((‖m‖₊ : ℝ) / 2)^2)) := by
  let Y (i : Fin n) (x : Ω) := -X i x
  have hY : iIndepFun Y μ := hindep.comp (fun _ => Neg.neg) (fun _ => measurable_neg)
  let Z (i : Fin n) (x : Ω) := Y i x + s
  have hZ : iIndepFun Z μ := hY.comp (fun _ y => y + s) (fun _ => measurable_id.add_const s)
  let c : ℝ≥0 := (‖m‖₊ / 2)^2
  have hsG (k : Fin n) : HasSubgaussianMGF (Z k) c μ := by
    have hYm : AEMeasurable (Y k) μ := (hm k).neg
    have hYa : ∀ᵐ x ∂μ, Y k x ∈ Icc (-m) 0 := by
      filter_upwards [hX k] with x hx
      exact ⟨neg_le_neg hx.2, neg_nonpos.mpr hx.1⟩
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) hYm hYa
    have he : ∫ x, Y k x ∂μ = -s := by simp [Y, integral_neg, hmean]
    simpa [he, Y, Z, c, sub_neg_eq_add, sub_eq_add_neg] using h
  have heps : 0 ≤ (s - r) * n := mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg _)
  have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ
    (s := Finset.univ) (fun i _ => hsG i) heps
  apply (measureReal_mono (s₂ := {x | (s - r) * n ≤ ∑ k, Z k x}) ?_).trans
  · simpa [c, Finset.sum_const, mul_assoc, mul_comm, mul_left_comm] using hb
  · intro x hx
    change ∑ k, X k x < r * n at hx
    change (s - r) * n ≤ ∑ k, (-X k x + s)
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith

/-- Exponential simultaneous success bound once the success mass is confined
    to the union of lower-tail masks. -/
theorem format_dimension_success_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin u → Fin n → Ω → ℝ) (m s r : ℝ) (hr : r ≤ s)
    (hindep : ∀ i, iIndepFun (X i) μ) (hm : ∀ i k, AEMeasurable (X i k) μ)
    (hX : ∀ i k, ∀ᵐ x ∂μ, X i k x ∈ Icc 0 m) (hmean : ∀ i k, ∫ x, X i k x ∂μ = s)
    (OK : Set Ω) (hOK : μ OK ≤ μ (⋃ i, {x | ∑ k, X i k x < r * n})) :
    μ.real OK ≤ u * Real.exp (-((s - r) * n)^2 / (2 * n * ((‖m‖₊ : ℝ) / 2)^2)) := by
  calc
    μ.real OK ≤ μ.real (⋃ i, {x | ∑ k, X i k x < r * n}) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hOK
    _ ≤ ∑ i, μ.real {x | ∑ k, X i k x < r * n} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin u, Real.exp (-((s - r) * n)^2 / (2 * n * ((‖m‖₊ : ℝ) / 2)^2)) :=
      Finset.sum_le_sum fun i _ => format_dimension_lower_tail μ (X i) m s r hr
        (hindep i) (hm i) (hX i) (hmean i)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms Network.format_linear_restrict_equal
#print axioms Network.format_success_escapes_masks
#print axioms Network.format_dimension_success_bound

end Network
