import Network.SlidingEntropy
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace Network

open Set MeasureTheory
open scoped ENNReal

variable {K : Set ℝ} (T : SeparatedPartitions K)

noncomputable def atomGap (j : ℕ) : ℝ := T.separation * T.lambda ^ j

theorem atomGap_pos (j : ℕ) : 0 < atomGap T j :=
  mul_pos T.separation_pos (pow_pos T.lambda_pos _)

/-- Read a cell within half a gap, using a fixed default if no such point exists. -/
noncomputable def readAtom (j : ℕ) (y : ℝ) : Fin (T.size j) := by
  classical
  exact if h : ∃ z ∈ K, dist y z < atomGap T j / 2 then T.label j (Classical.choose h)
    else T.label j 0

theorem readAtom_correct {j : ℕ} {x y : ℝ} (hx : x ∈ K) (h : dist y x < atomGap T j / 2) :
    readAtom T j y = T.label j x := by
  have he : ∃ z ∈ K, dist y z < atomGap T j / 2 := ⟨x,hx,h⟩
  rw [readAtom, dite_eq_left he]
  by_contra hn
  obtain ⟨hz,hyz⟩ := Classical.choose_spec he
  have hsep : atomGap T j ≤ dist (Classical.choose he) x := T.gap_bound j _ _ hz hx hn
  have htri := dist_triangle (Classical.choose he) y x
  rw [dist_comm _ y] at htri
  linarith

/-- A label error costs at least the square of a quarter gap in the original
    analog reconstruction, even after perturbing the terminal output. -/
theorem readAtom_miss {j : ℕ} {x y z : ℝ} (hx : x ∈ K)
    (hzy : dist z y ≤ atomGap T j / 4) :
    (if (readAtom T j z).val = (T.label j x).val then (0 : ℝ≥0∞) else 1) ≤
      ENNReal.ofReal ((4 / atomGap T j)^2) * ENNReal.ofReal ((y - x)^2) := by
  split
  · exact zero_le
  · rename_i hn
    have h : atomGap T j / 4 ≤ dist y x := by
      by_contra! hh
      apply hn
      exact congrArg Fin.val (readAtom_correct T hx ((dist_triangle z y x).trans_lt (by linarith)))
    have hpos := atomGap_pos T j
    rw [Real.dist_eq] at h
    have hge : 1 ≤ 4 / atomGap T j * |y-x| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hsq := one_le_pow₀ hge (n := 2)
    rw [mul_pow, sq_abs] at hsq
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.one_le_ofReal.mpr hsq

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Only the raw inputs here remain real. Each intermediate wire has exactly
    its prescribed number of coordinates, each in an alphabet of size Q. -/
abbrev LabelDiagram (d : Fin s → ℕ) (b : Fin n → ℕ) (P Q : ℕ) :=
  Diagram G (fun i => Block (d i))
    (fun v => Digits (outputBase G P Q v) (outputDim G d b v))

noncomputable def normalizedLabelError {j Q : ℕ} (F : LabelDiagram G d b (T.size j) Q)
    (x : Source d) : ℝ≥0∞ :=
  (↑(∑ i, d i) : ℝ≥0∞)⁻¹ *
    ∑ v : DemandGate G, ∑ k : Fin (outputDim G d b v),
      if (run G F x v k).val =
          (T.label j (wanted G (demandGroup_spec G v) x k)).val then 0 else 1

def SameContext (a : ℕ) (base x : Source d) : Prop :=
  Supported K x ∧ ∀ i k, T.label a (x i k) = T.label a (base i k)

noncomputable def windowRadius (a : ℕ) : ℝ := T.diameter * T.lambda ^ a

noncomputable def windowBudget (Z : ℝ) (m : ℕ) : ℕ :=
  ⌈4 * Z^2 * (T.diameter / T.separation) * (1 / T.lambda)^m + Z⌉₊

theorem windowBudget_covers {Z : ℝ} (hZ : 0 < Z) (a m : ℕ) :
    let η := atomGap T (a+m) / (4 * Z)
    Z * (windowRadius T a + η) ≤ η * windowBudget T Z m := by
  let η := atomGap T (a+m) / (4 * Z)
  have hη : 0 < η := div_pos (atomGap_pos T _) (by positivity)
  have he : Z * (windowRadius T a + η) / η =
      4 * Z^2 * (T.diameter / T.separation) * (1 / T.lambda)^m + Z := by
    have hl := T.lambda_pos
    have hs := T.separation_pos
    dsimp only [η, windowRadius, atomGap]
    rw [pow_add, div_pow, one_pow]
    field_simp
  dsimp only
  rw [mul_comm _ (↑(windowBudget T Z m) : ℝ)]
  exact (div_le_iff₀ hη).mp (he.trans_le (Nat.le_ceil _))

set_option maxHeartbeats 1900000 in
/-- 607 §3.1, with one fixed context tuple. Quantize and re-run the actual
    downstream gates. The alphabet depends on the window length and gains,
    independently of the starting depth and the block dimensions. -/
theorem window_quantize (f : Analog G d b) {L : Fin n → NNReal} (hL : Gains G L f)
    {M : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2 * (L v : ℝ) ≤ M)
    (a m : ℕ) (base : Source d) (hbase : Supported K base) :
    ∃ F : LabelDiagram G d b (T.size (a+m)) (2*windowBudget T (M^n) m+1),
      ∀ x, SameContext T a base x →
      normalizedLabelError T G (j := a+m) F x ≤
        ENNReal.ofReal ((4 / atomGap T (a+m))^2) * normalizedSquareError G f x := by
  let η := atomGap T (a+m) / (4 * M^n)
  let B := windowBudget T (M^n) m
  let R := windowRadius T a
  have hR : 0 ≤ R := mul_nonneg T.diameter_nonneg (pow_nonneg T.lambda_pos.le _)
  have hMn : 0 < M^n := pow_pos (by linarith) _
  have hη : 0 < η := div_pos (atomGap_pos T _) (by positivity)
  let c : Values d b G := run G f base
  let q (v : Fin n) (z : Block (outputDim G d b v)) : Block (outputDim G d b v) :=
    fun k => gridRound (c v k) η (z k)
  let fq := quantizedInputs G f q
  have hq (v : Fin n) (z : Block (outputDim G d b v)) : dist (q v z) z ≤ η :=
    (dist_pi_le_iff hη.le).2 fun k => gridRound_error (c v k) (z k) hη
  let decode := readAtom T (a+m)
  let labels := labelOutput G B c η decode
  let F : LabelDiagram G d b (T.size (a+m)) (2*B+1) := fun v inputs =>
    labels v (f v (inputs.1, fun w =>
      readWire G c η (G.incomingWire v w w.property) (inputs.2 w)))
  refine ⟨F, fun x hx => ?_⟩
  have hraw : dist x base ≤ R :=
    (dist_pi_le_iff hR).2 fun i => (dist_pi_le_iff hR).2 fun k =>
      T.diam_bound a _ _ (hx.1 i k) (hbase i k) (hx.2 i k)
  have hpow (w : Fin n) : M ^ (w.val + 1) ≤ M ^ n :=
    pow_le_pow_right₀ hM (Nat.succ_le_of_lt w.isLt)
  have hbound (w : Fin n) : dist (run G fq x w) (c w) ≤ η * B := calc
    _ ≤ M ^ (w.val + 1) * (R + η) :=
      quantized_propagation G f q hL hM hLM hR hη.le hraw hq w
    _ ≤ M ^ n * (R + η) := mul_le_mul_of_nonneg_right (hpow w) (add_nonneg hR hη.le)
    _ ≤ _ := windowBudget_covers T hMn a m
  have hrun (w : Fin n) : run G F x w = labels w (run G fq x w) := by
    apply run_unique
    intro u
    rw [run_ports G fq x u]
    change labels u (f u (fun j => x j, fun j : G.incoming u => q j (run G fq x j))) =
      labels u (f u (fun j => x j, fun j : G.incoming u =>
        readWire G c η (G.incomingWire u j j.property) (labels j (run G fq x j))))
    congr 2
    apply Prod.ext
    · rfl
    · funext j
      exact (readWire_labelOutput G B c hη decode (G.incomingWire u j j.property)
        (run G fq x j) (hbound j)).symm
  unfold normalizedLabelError normalizedSquareError
  rw [mul_left_comm (ENNReal.ofReal _), Finset.mul_sum (a := ENNReal.ofReal _)]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hperturb : dist (run G fq x v k) (run G f x v k) ≤ atomGap T (a+m) / 4 := by
    have h := quantized_propagation G f q hL hM hLM (R := 0) le_rfl hη.le
      (x := x) (y := x) (by simp) hq v
    rw [zero_add] at h
    refine (dist_le_pi_dist _ _ k).trans (h.trans
      ((mul_le_mul_of_nonneg_right (hpow v) hη.le).trans_eq ?_))
    dsimp [η]
    field_simp
  have htarget : wanted G (demandGroup_spec G v) x k ∈ K := hx.1 _ _
  have hv : G.demand v ≠ none := by rw [demandGroup_spec G v]; simp
  rw [hrun]
  simp only [labels, labelOutput, dite_eq_right hv, Fin.val_cast]
  exact readAtom_miss T htarget hperturb

/-- The same finite diagram works for every conditional law on this context.
    A lower integral formulation does not require a density or atomlessness. -/
theorem window_quantize_integral (f : Analog G d b) {L : Fin n → NNReal} (hL : Gains G L f)
    {M : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2 * (L v : ℝ) ≤ M)
    (a m : ℕ) (base : Source d) (hbase : Supported K base) :
    ∃ F : LabelDiagram G d b (T.size (a+m)) (2*windowBudget T (M^n) m+1),
      ∀ ν : Measure (Source d), (∀ᵐ x ∂ν, SameContext T a base x) →
      (∫⁻ x, normalizedLabelError T G (j := a+m) F x ∂ν) ≤
        ENNReal.ofReal ((4 / atomGap T (a+m))^2) * ∫⁻ x, normalizedSquareError G f x ∂ν := by
  obtain ⟨F,hF⟩ := window_quantize T G f hL hM hLM a m base hbase
  refine ⟨F, fun ν hν => ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hν.mono hF)

#print axioms Network.window_quantize
#print axioms Network.window_quantize_integral

end Network
