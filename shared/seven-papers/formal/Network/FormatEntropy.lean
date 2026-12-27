import Network.IntervalDigits
import Network.SlidingEntropy
import Mathlib.Order.LiminfLimsup

namespace Network

open Set Filter Finset MeasureTheory
open scoped _root_.Topology

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- These are the actual interval prefix labels used by the raw-side parity
    decoder, including the last cell at the endpoint one. -/
noncomputable def formatPrefix (B j : ℕ) [NeZero B] (x : ℝ) : Fin (B^j) :=
  ⟨prefixIndex B j x,
    (min_le_left _ _).trans_lt (Nat.sub_lt (pow_pos (NeZero.pos B) _) (by decide))⟩

theorem formatPrefix_measurable (B j : ℕ) [NeZero B] : Measurable (formatPrefix B j) := by
  let f (k : ℕ) : Fin (B^j) := if h : k < B^j then ⟨k,h⟩ else ⟨0, pow_pos (NeZero.pos B) _⟩
  have h : (fun x => f (prefixIndex B j x)) = formatPrefix B j := by
    funext x
    rw [show f (prefixIndex B j x) = ⟨prefixIndex B j x, (formatPrefix B j x).isLt⟩
       by exact dite_eq_left (formatPrefix B j x).isLt]
    rfl
  rw [← h]
  exact (measurable_of_countable f).comp (measurable_prefixIndex B j)

def formatPrefixParent (B j : ℕ) [NeZero B] (k : Fin (B^(j+1))) : Fin (B^j) :=
  ⟨k.val / B, (Nat.div_lt_iff_lt_mul (NeZero.pos B)).mpr (by simpa [pow_succ] using k.isLt)⟩

theorem formatPrefix_parent (B j : ℕ) [NeZero B] {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    formatPrefixParent B j (formatPrefix B (j+1) x) = formatPrefix B j x :=
  Fin.ext (prefixIndex_div (NeZero.pos B) j hx)

theorem formatPrefix_branch (B j : ℕ) [NeZero B] (i : Fin (B^j)) :
    (fiberFinset (formatPrefixParent B j) i).card ≤ B := by
  classical
  let F := fiberFinset (formatPrefixParent B j) i
  let f (k : Fin (B^(j+1))) : Fin B := ⟨k.val % B, Nat.mod_lt _ (NeZero.pos B)⟩
  calc
    F.card ≤ (Finset.univ : Finset (Fin B)).card := by
      apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
      intro x hx y hy he
      have hx' := congrArg Fin.val ((mem_fiberFinset _ _ _).mp hx)
      have hy' := congrArg Fin.val ((mem_fiberFinset _ _ _).mp hy)
      have he' := congrArg Fin.val he
      change x.val % B = y.val % B at he'
      change x.val / B = i.val at hx'
      change y.val / B = i.val at hy'
      apply Fin.ext
      rw [← Nat.mod_add_div x.val B, ← Nat.mod_add_div y.val B, he', hx', hy']
    _ = B := by simp

noncomputable def formatPrefixEntropy (B j : ℕ) [NeZero B] : ℝ :=
  shannonBits (atomMass μ (formatPrefix B j))

theorem formatPrefixEntropy_zero (B : ℕ) [NeZero B] : formatPrefixEntropy μ B 0 = 0 := by
  have he (i : Fin (B^0)) : atomMass μ (formatPrefix B 0) i = 1 := by
    have h : formatPrefix B 0 ⁻¹' {i} = Set.univ := by
      ext x
      have : Subsingleton (Fin (B^0)) := by rw [pow_zero]; infer_instance
      change (formatPrefix B 0 x ∈ ({i} : Set _)) ↔ True
      simp only [mem_singleton_iff, iff_true]
      exact Subsingleton.elim _ _
    unfold atomMass
    rw [h, measure_univ, ENNReal.toReal_one]
  unfold formatPrefixEntropy shannonBits shannon
  have hz (i : Fin (B^0)) : Real.negMulLog (atomMass μ (formatPrefix B 0) i) = 0 := by
    rw [he i, Real.negMulLog_one]
  simp only [hz, Finset.sum_const_zero, zero_div]

theorem formatPrefix_mass_parent (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (B j : ℕ) [NeZero B] :
    marginalMass (atomMass μ (formatPrefix B (j+1))) (formatPrefixParent B j) =
      atomMass μ (formatPrefix B j) := by
  classical
  funext i
  rw [marginalMass]
  simp only [atomMass, ← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _)]
  rw [sum_measure_preimage_singleton _ (fun k _ =>
    formatPrefix_measurable B (j+1) (measurableSet_singleton k))]
  congr 1
  apply measure_congr
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hμ
  filter_upwards [hae] with x hx
  change (formatPrefix B (j+1) x ∈ fiberFinset (formatPrefixParent B j) i) ↔
    (formatPrefix B j x = i)
  rw [mem_fiberFinset, formatPrefix_parent B j hx]

/-- Actual conditional prefix entropy, expressed as the increment of the
    cumulative entropy. The bound is independent of depth. -/
theorem formatPrefix_entropy_increment (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (B j : ℕ) [NeZero B] :
    0 ≤ formatPrefixEntropy μ B (j+1) - formatPrefixEntropy μ B j ∧
    formatPrefixEntropy μ B (j+1) - formatPrefixEntropy μ B j ≤ Real.logb 2 B := by
  have ht := shannonBits_branch_bound (atomMass μ (formatPrefix B (j+1)))
    (formatPrefixParent B j) (atomMass_nonneg _ _) (atomMass_sum μ (formatPrefix_measurable B (j+1)))
    B (NeZero.pos B) (formatPrefix_branch B j)
  simpa only [formatPrefixEntropy, formatPrefix_mass_parent μ hμ] using ht

theorem formatPrefix_entropy_telescope (B j : ℕ) [NeZero B] :
    (∑ k ∈ Finset.range j, (formatPrefixEntropy μ B (k+1) - formatPrefixEntropy μ B k)) =
      formatPrefixEntropy μ B j := by
  induction j with
  | zero => simp [formatPrefixEntropy_zero]
  | succ j ih => rw [sum_range_succ, ih]; ring

noncomputable def formatPrefixUpperDimension (B : ℕ) [NeZero B] : ℝ :=
  Filter.limsup (fun j : ℕ => formatPrefixEntropy μ B j / ((j : ℝ)*Real.logb 2 B)) atTop

/-- The uniform cumulative budget used for prefetching variable-rate prefix
    levels. The finitely many early levels are included in the additive slack. -/
theorem formatPrefix_budget (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (B : ℕ) [NeZero B]
    (hB : 1 < B) {a : ℝ} (ha : formatPrefixUpperDimension μ B < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, formatPrefixEntropy μ B j ≤
      a * j * Real.logb 2 B + C := by
  have hb : 0 < Real.logb 2 (B : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hB)
  have hub (j : ℕ) : formatPrefixEntropy μ B j ≤ (j : ℝ)*Real.logb 2 B := by
    induction j with
    | zero => simp [formatPrefixEntropy_zero]
    | succ j ih =>
      have hh := (formatPrefix_entropy_increment μ hμ B j).2
      push_cast
      linarith
  unfold formatPrefixUpperDimension at ha
  have hbound := eventually_lt_of_limsup_lt ha (isBoundedUnder_of ⟨(1 : ℝ), fun j => by
    by_cases hj : j = 0
    · simp [hj]
    · have hpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      exact (div_le_iff₀ (mul_pos hpos hb)).mpr (by simpa only [one_mul] using hub j)⟩)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hbound.and (eventually_ge_atTop (1 : ℕ)))
  let C : ℝ := ∑ j ∈ Finset.range J, max 0 (formatPrefixEntropy μ B j - a * j * Real.logb 2 B)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨C, hC, fun j => ?_⟩
  by_cases hj : J ≤ j
  · obtain ⟨he, hpos⟩ := hJ j hj
    have hpos' : (0 : ℝ) < j := by exact_mod_cast hpos
    have hh := (div_lt_iff₀ (mul_pos hpos' hb)).mp he
    linarith
  · have he : formatPrefixEntropy μ B j - a * j * Real.logb 2 B ≤ C :=
      (le_max_right _ _).trans (Finset.single_le_sum (f := fun k => max 0 (formatPrefixEntropy μ B k - a * k * Real.logb 2 B))
        (fun _ _ => le_max_left _ _)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hj)))
    linarith

#print axioms Network.formatPrefix_entropy_increment
#print axioms Network.formatPrefix_budget

end Network
