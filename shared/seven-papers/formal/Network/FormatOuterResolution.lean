import Network.FormatOuterCode
import Network.FormatGridEntropy
import Network.FormatDAG

namespace Network

open Set Filter MeasureTheory Finset
open scoped _root_.Topology ENNReal NNReal

variable {s d b : ℕ} {S : SideInfo s}

/-- The quantization of the original measurable broadcast is measurable. -/
theorem formatWireLabel_measurable (η R : ℝ) :
    Measurable (formatWireLabel (b := b) η R) :=
  Measurable.of_eval fun k => (formatFiniteShift_measurable _ 0 η).comp (measurable_pi_apply k)

/-- One resolution of the converse, from the actual decoder-only model.
    The integer alphabet and the conversion to a uniform binary block code
    are both explicit. -/
theorem format_quantized_outer_code {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {R η a c t τ : ℝ} {L : NNReal}
    (f : IndexCode S d b ℝ ℝ) (hfm : Measurable f.send)
    (hL : DecoderGains f L) (hR : EncoderBound f R)
    (hη : 0 < η) (ha : 0 < a) (ht : 0 < t) (hτ : 0 < τ) (hgain : (L : ℝ)*η ≤ t/2)
    (hfinite : formatIndexMSE S μ f ≠ ∞)
    {N tbits bb : ℕ} (hs : 0 < s) (hd : 0 < d) (hD : 16*(2*N+1) ≤ d)
    (hbits : tbits*Real.log 2 ≤ d*(shannon (atomMass μ (formatFiniteShift N c a)) -
      6-(2*τ)*Real.log (((2*N+1 : ℕ) : ℝ)+1)))
    (hwire : (2*⌈R/η⌉₊+1)^b ≤ 2^bb) :
    ∃ g : IndexBinary S tbits bb,
      1 - formatIndexSuccessProbability g ≤
        (2 : ℝ)^s * (((s : ℝ≥0∞) / ENNReal.ofReal τ) *
          (μ {x | ¬ FormatCellMargin c a t x} +
            (ENNReal.ofReal ((t/2)^2))⁻¹ * formatIndexMSE S μ f)).toReal := by
  classical
  let X := Fin s → Block d
  let Q := formatFiniteShift N c a
  let W := 2*⌈R/η⌉₊+1
  have : NeZero W := ⟨by dsimp [W]; omega⟩
  let send (x : X) : Digits W b := formatWireLabel η R (f.send x)
  let recv (i : Fin s) (z : Digits W b × ((j : S i) → Block d)) : Digits (2*N+1) d :=
    wordLabel Q (f.decode i (formatWireRead η R z.1, z.2))
  let ν := iidSource μ (fun _ : Fin s => d)
  have hQ := formatFiniteShift_measurable N c a
  have hsend : Measurable send := (formatWireLabel_measurable η R).comp hfm
  have hdec (i : Fin s) : Measurable (fun x : X => recv i (send x, fun j => x j)) :=
    (measurable_wordLabel hQ).comp ((hL i).continuous.measurable.comp
      (((measurable_of_finite (formatWireRead (b := b) η R)).comp hsend).prodMk
        (Measurable.of_eval fun j => measurable_pi_apply j.val)))
  obtain ⟨g,hg⟩ := format_outer_to_binary measurableSet_Icc hμ Q hQ hd hD hτ hbits hwire send recv hdec
  refine ⟨g, hg.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let loss (x : X) (i : Fin s) (k : Fin d) :=
    ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2)
  let miss (x : X) (i : Fin s) (k : Fin d) :=
    if Q (x i k) = recv i (send x, fun j => x j) k then (0 : ℝ≥0∞) else 1
  let κ := (ENNReal.ofReal ((t/2)^2))⁻¹
  let Boundary := μ {z | ¬ FormatCellMargin c a t z}
  have hml (i : Fin s) (k : Fin d) : Measurable (fun x => loss x i k) := by
    have hf' := (hL i).continuous.measurable.comp (hfm.prodMk
      (Measurable.of_eval fun j : S i => measurable_pi_apply j.val))
    exact ((((measurable_pi_apply k).comp hf').sub
      ((measurable_pi_apply k).comp (measurable_pi_apply i))).pow_const 2).ennreal_ofReal
  have hmm (i : Fin s) (k : Fin d) : Measurable (fun x => miss x i k) := by
    exact (measurable_of_finite (fun z : Fin (2*N+1) × Fin (2*N+1) =>
      if z.1 = z.2 then (0 : ℝ≥0∞) else 1)).comp
        ((hQ.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))).prodMk
          ((measurable_pi_apply k).comp (hdec i)))
  have hc (i : Fin s) (k : Fin d) : (∫⁻ x, miss x i k ∂ν) ≤ Boundary + κ * ∫⁻ x, loss x i k ∂ν := by
    apply le_trans _ (format_hamming_expectation hμ f hfm hL hR hη ha ht hgain i k (c := c))
    apply lintegral_mono
    intro x
    by_cases he : formatShiftedIndex c a
      (f.decode i (formatWireRead η R (formatWireLabel η R (f.send x)), fun j => x j) k) =
      formatShiftedIndex c a (x i k)
    · have hQ' : Q (x i k) = recv i (send x, fun j => x j) k :=
        formatFiniteShift_of_eq N he.symm
      simp [miss, hQ']
    · have hx : x ∈ {y : X | formatShiftedIndex c a
          (f.decode i (formatWireRead η R (formatWireLabel η R (f.send y)), fun j => y j) k) ≠
            formatShiftedIndex c a (y i k)} := he
      rw [Set.indicator_of_mem hx]
      change (if Q (x i k) = recv i (send x, fun j => x j) k then (0 : ℝ≥0∞) else 1) ≤ 1
      split <;> simp
  let D := (ENNReal.ofReal (τ*d))⁻¹
  have hdiv : ∀ x : X, ENNReal.ofReal ((∑ i, misses (wordLabel Q (x i))
      (recv i (send x, fun j => x j))) / (τ*d)) = D * ∑ i, ∑ k, miss x i k := by
    intro x
    rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, mul_comm]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => format_misses_nonneg _ _)]
    apply Finset.sum_congr rfl
    intro i _
    unfold misses
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> norm_num)]
    exact Finset.sum_congr rfl fun k _ => by by_cases h : Q (x i k) = recv i (send x, fun j => x j) k <;>
      simp [wordLabel, miss, h]
  have hsum (u : (Fin s → Block d) → Fin s → Fin d → ℝ≥0∞)
      (hu : ∀ i k, Measurable (fun x => u x i k)) :
      (∫⁻ x, ∑ i, ∑ k, u x i k ∂ν) = ∑ i, ∑ k, ∫⁻ x, u x i k ∂ν := by
    rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun k _ => hu i k)]
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ (fun k _ => hu i k)
  let M : ℝ≥0∞ := ((s*d : ℕ) : ℝ≥0∞)
  have hM : M ≠ 0 := by
    dsimp [M]
    exact_mod_cast Nat.mul_ne_zero hs.ne' hd.ne'
  have hM' : M ≠ ∞ := ENNReal.natCast_ne_top _
  have hMSE : M * formatIndexMSE S μ f = ∑ i, ∑ k, ∫⁻ x, loss x i k ∂ν := by
    have hnorm : (↑(∑ _ : Fin s, d) : ℝ≥0∞) = M := by simp [M, Nat.cast_mul]
    unfold formatIndexMSE
    rw [hnorm, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun k _ => hml i k), ← mul_assoc,
      ENNReal.mul_inv_cancel hM hM', one_mul, hsum loss hml]
  have hLsum : ∑ i, ∑ k, ∫⁻ x, miss x i k ∂ν ≤
      M * (Boundary + κ * formatIndexMSE S μ f) := calc
    _ ≤ ∑ i : Fin s, ∑ k : Fin d, (Boundary + κ * ∫⁻ x, loss x i k ∂ν) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hc i k
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, M]
      rw [← hMSE, mul_add, mul_assoc, mul_comm κ]
      simp only [M, Nat.cast_mul]
      ac_rfl
  have hD : D*M = (s : ℝ≥0∞) / ENNReal.ofReal τ := by
    dsimp [D, M]
    rw [ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_natCast, ENNReal.mul_inv,
      Nat.cast_mul, div_eq_mul_inv]
    have he0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show (ENNReal.ofReal τ)⁻¹ * (d : ℝ≥0∞)⁻¹ * ((s : ℝ≥0∞)*d) =
      (s : ℝ≥0∞)*(ENNReal.ofReal τ)⁻¹ * ((d : ℝ≥0∞)⁻¹*d) by ac_rfl,
      ENNReal.inv_mul_cancel he0 (ENNReal.natCast_ne_top d), mul_one]
    all_goals simp [ENNReal.ofReal_eq_zero, not_le.mpr hτ, hd.ne']
  have htotal : (∫⁻ x, ENNReal.ofReal ((∑ i, misses (wordLabel Q (x i))
    (recv i (send x, fun j => x j)))/(τ*d)) ∂ν) ≤
    ((s : ℝ≥0∞) / ENNReal.ofReal τ) * (Boundary + κ * formatIndexMSE S μ f) := by
    simp_rw [hdiv]
    rw [lintegral_const_mul D (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun k _ => hmm i k), hsum miss hmm, ← hD, mul_assoc]
    exact mul_le_mul_right hLsum D
  apply ENNReal.toReal_mono _ htotal
  have hτ' : ENNReal.ofReal τ ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using hτ
  have ht' : ENNReal.ofReal ((t/2)^2) ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr (by positivity : 0 < (t/2)^2)]
  exact ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top s) hτ')
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ht') hfinite⟩)

#print axioms Network.format_quantized_outer_code

end Network
