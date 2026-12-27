import Network.OuterDiagram

namespace Network

open MeasureTheory Finset
open scoped ENNReal

variable {s n l m : ℕ} {K : Set ℝ} (T : SeparatedPartitions K)
    (G : Topology s n) {D A : Fin s → ℕ} {b c : Fin n → ℕ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem blockError_from_sum (g : Discrete G A c 2 2) (cost : BinarySources A → ℝ≥0∞)
    {τ : ℝ} (hτ : 0 < τ) {C Z : ℝ≥0∞}
    (hbad : ∀ x, ¬BinarySuccess G g x → ENNReal.ofReal τ ≤ C * cost x)
    (hsum : ∑ x, cost x ≤ (Fintype.card (BinarySources A) : ℝ≥0∞) * Z) :
    ENNReal.ofReal (binaryBlockError G g) ≤ (ENNReal.ofReal τ)⁻¹ * (C * Z) := by
  classical
  let bad := univ.filter fun x : BinarySources A => ¬BinarySuccess G g x
  let N := Fintype.card (BinarySources A)
  have hN : 0 < N := Fintype.card_pos
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : (bad.card : ℝ≥0∞) * ENNReal.ofReal τ ≤ (N : ℝ≥0∞) * (C * Z) := by
    calc
      _ = ∑ _ ∈ bad, ENNReal.ofReal τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, C * cost x := sum_le_sum fun x hx => hbad x (mem_filter.mp hx).2
      _ ≤ ∑ x, C * cost x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => zero_le
      _ ≤ _ := by rw [← mul_sum, mul_left_comm (N : ℝ≥0∞)]; exact mul_le_mul_right hsum _
  change ENNReal.ofReal ((bad.card : ℝ)/N) ≤ _
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ← ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr hτ).ne'
      ENNReal.ofReal_ne_top, mul_div_assoc', ENNReal.div_le_iff hN' (by finiteness)]
  simpa only [mul_comm] using hle

noncomputable def windowErrorConstant (T : SeparatedPartitions K) (s l m : ℕ) (τ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal τ)⁻¹ * ((ENNReal.ofReal (2*((T.size (l+m) : ℝ)+1)) *
    ENNReal.ofReal ((4 / atomGap T (l+m))^2)) * 2^s)

theorem windowErrorConstant_finite {τ : ℝ} (hτ : 0 < τ) (s l m : ℕ) :
    windowErrorConstant T s l m τ ≠ ⊤ := by
  unfold windowErrorConstant
  have h := (ENNReal.ofReal_pos.mpr hτ).ne'
  finiteness

set_option maxHeartbeats 1200000 in
/-- The complete finite-window lower conversion. One binary code on the
    original graph, with uniform block error bounded by the original MSE
    times a constant independent of all spatial dimensions. -/
theorem finite_window_to_binary (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    (F : Analog G D b) {L : Fin n → NNReal} (hL : Gains G L F)
    {M : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2 * (L v : ℝ) ≤ M)
    (hfit : ∀ i, bookFits T μ l m (D i) (A i))
    (hw : ∀ v, G.demand v = none → (2*windowBudget T (M^n) m+1)^b v ≤ 2^c v)
    {τ : ℝ} (hτ : 0 < τ) (hd : ∀ i, A i ≠ 0 → 0 < D i ∧ τ * (∑ j, D j : ℕ) ≤ D i) :
    ∃ g : Discrete G A c 2 2, ENNReal.ofReal (binaryBlockError G g) ≤
      windowErrorConstant T s l m τ * normalizedMSE G μ F := by
  obtain ⟨E,hE,hsum⟩ := select_outer_books T G hK hμ F hL hfit
  let raw (x : BinarySources A) : Source D := fun i => E i (x i)
  let base : Source D := fun i => E i 0
  have hbase : Supported K base := fun i k => (hE i).1 0 k
  have hcontext (x : BinarySources A) : SameContext T l base (raw x) :=
    ⟨fun i k => (hE i).1 _ k,fun i k => congrFun ((hE i).2.1 _ _) k⟩
  obtain ⟨H,hH⟩ := window_quantize T G F hL hM hLM l m base hbase
  obtain ⟨g,hg⟩ := outer_failure_bound T G H E hE hw hτ hd
  let C := ENNReal.ofReal (2*((T.size (l+m) : ℝ)+1))
  let B := ENNReal.ofReal ((4 / atomGap T (l+m))^2)
  have hbad (x : BinarySources A) (hx : ¬BinarySuccess G g x) :
      ENNReal.ofReal τ ≤ C * B * normalizedSquareError G F (raw x) := by
    rw [mul_assoc]
    exact (hg x hx).trans (mul_le_mul_right (hH _ (hcontext x)) C)
  refine ⟨g,?_⟩
  have hh := blockError_from_sum G g (fun x => normalizedSquareError G F (raw x)) hτ
    (Z := 2^s * normalizedMSE G μ F) hbad (by rw [← mul_assoc]; exact hsum)
  simpa only [windowErrorConstant,C,B,mul_assoc] using hh

#print axioms Network.finite_window_to_binary

end Network
