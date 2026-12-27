import Network.FormatOuterResolution

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

variable {s : ℕ} {S : SideInfo s}

/-- Lower bounds on the finite binary width transfer at a fixed scalar
    resolution after the large spatial block limit. -/
theorem format_resolution_rate_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (hs : 0 < s)
    {R ρ β : ℝ} {L : NNReal} {d b : ℕ → ℕ} (f : ∀ k, IndexCode S (d k) (b k) ℝ ℝ)
    (hd : Tendsto d atTop atTop)
    (hR : ∀ k, Measurable (f k).send ∧ EncoderBound (f k) R ∧ DecoderGains (f k) L)
    (he : Tendsto (fun k => formatIndexMSE S μ (f k)) atTop (𝓝 0))
    (hr : Tendsto (fun k => (b k : ℝ)/d k) atTop (𝓝 ρ))
    (hβ : ∀ {d b} (g : IndexBinary S d b), 0 < d → IndexExact univ g → β*d ≤ b)
    {η a c t τ u : ℝ} (hη : 0 < η) (ha : 0 < a) (ht : 0 < t) (hτ : 0 < τ)
    (hgain : (L : ℝ)*η ≤ t/2) (hu : 0 < u) (N : ℕ)
    (hbits : u*Real.log 2 ≤ shannon (atomMass μ (formatFiniteShift N c a)) -
      6-(2*τ)*Real.log (((2*N+1 : ℕ) : ℝ)+1))
    (hBoundary : (2 : ℝ)^s * ((s : ℝ)/τ) * μ.real {x | ¬ FormatCellMargin c a t x} < 1/2) :
    β*u ≤ ρ * (Nat.clog 2 (2*⌈R/η⌉₊+1) : ℝ) := by
  let w := Nat.clog 2 (2*⌈R/η⌉₊+1)
  let n (k : ℕ) := ⌊u*d k⌋₊
  let M := μ {x | ¬ FormatCellMargin c a t x}
  let A := (s : ℝ≥0∞) / ENNReal.ofReal τ
  let κ := (ENNReal.ofReal ((t/2)^2))⁻¹
  have hM : M ≠ ∞ := measure_ne_top _ _
  have hA : A ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top s) (by simp [ENNReal.ofReal_eq_zero, hτ.not_ge])
  have hκ : κ ≠ ∞ := ENNReal.inv_ne_top.mpr
    (by simp [ENNReal.ofReal_eq_zero, not_le.mpr (by positivity : 0 < (t/2)^2)])
  have hLim : Tendsto (fun k => (2:ℝ)^s*(A*(M+κ*formatIndexMSE S μ (f k))).toReal)
      atTop (𝓝 ((2:ℝ)^s * ((s:ℝ)/τ) * μ.real {x | ¬ FormatCellMargin c a t x})) := by
    have herr := ENNReal.Tendsto.mul (tendsto_const_nhds (x := κ))
      (Or.inr (by simp : (0 : ℝ≥0∞) ≠ ∞)) he (Or.inr hκ)
    have hsum := tendsto_const_nhds (x := M) |>.add herr
    have htend := ENNReal.Tendsto.mul (tendsto_const_nhds (x := A))
      (Or.inr (ENNReal.add_ne_top.mpr ⟨hM, by simp⟩)) hsum (Or.inr hA)
    simp only [mul_zero, add_zero] at htend
    have hreal := ((ENNReal.continuousAt_toReal (ENNReal.mul_ne_top hA hM)).tendsto.comp htend).const_mul
      ((2:ℝ)^s)
    simpa [Function.comp_def, A, M, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hτ.le, mul_assoc] using hreal
  have hdR : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (hdR.const_mul_atTop hu)
  have hratio : Tendsto (fun k => (n k : ℝ)/d k) atTop (𝓝 u) := by
    have hε := hdR.const_div_atTop (1 : ℝ)
    have hup := hε.const_add u
    have hlo := hε.const_sub u
    simp only [add_zero, sub_zero] at hup hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    · filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
      have hdk : (0 : ℝ) < d k := by exact_mod_cast hk
      change u - 1/(d k : ℝ) ≤ (n k : ℝ)/d k
      apply (le_div_iff₀ hdk).mpr
      rw [sub_mul, div_mul_cancel₀ _ hdk.ne']
      have h := Nat.lt_floor_add_one (u*d k)
      change u*d k < (n k : ℝ)+1 at h
      linarith
    · filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
      have hdk : (0 : ℝ) < d k := by exact_mod_cast hk
      change (n k : ℝ)/d k ≤ u + 1/(d k : ℝ)
      apply (div_le_iff₀ hdk).mpr
      rw [add_mul, div_mul_cancel₀ _ hdk.ne']
      exact (Nat.floor_le (by positivity : 0 ≤ u*d k)).trans (le_add_of_nonneg_right zero_le_one)
  have hheader : Tendsto (fun k => (Nat.clog 2 (n k*s+1) : ℝ)/d k) atTop (𝓝 0) := by
    have hT := ((format_header_negligible s).comp hn).mul hratio
    rw [zero_mul] at hT
    apply hT.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
    change ((Nat.clog 2 (n k*s+1) : ℝ)/n k)*((n k : ℝ)/d k) = _
    have hnk : (n k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [div_mul_div_comm, mul_comm (n k : ℝ) (d k : ℝ), mul_div_mul_right _ _ hnk]
  have hwindow : ∀ᶠ k in atTop, β*((n k : ℝ)/d k) ≤
      (b k : ℝ)/d k*w + (Nat.clog 2 (n k*s+1) : ℝ)/d k := by
    have hhE : ∀ᶠ k in atTop, formatIndexMSE S μ (f k) ≠ ∞ := by
      filter_upwards [he.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))] with k hk
      exact hk.ne
    filter_upwards [hLim.eventually (gt_mem_nhds hBoundary), hhE,
      hd.eventually (eventually_gt_atTop (0 : ℕ)), hd.eventually (eventually_ge_atTop (16*(2*N+1))),
      hn.eventually (eventually_gt_atTop 0)] with k hsuc hkFin hkD hkLarge hkN
    have hfloor : (n k : ℝ)*Real.log 2 ≤
        d k*(shannon (atomMass μ (formatFiniteShift N c a)) -
      6-(2*τ)*Real.log (((2*N+1 : ℕ) : ℝ)+1)) := by
      have h := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ u*d k))
        (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
      exact h.trans (by
        rw [mul_comm u, mul_assoc]
        exact mul_le_mul_of_nonneg_left hbits (Nat.cast_nonneg _))
    have hwire : (2*⌈R/η⌉₊+1)^b k ≤ 2^(b k*w) := by
      rw [Nat.mul_comm (b k) w, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    obtain ⟨g, hg⟩ := format_quantized_outer_code hμ (f k) (hR k).1 (hR k).2.2 (hR k).2.1
      hη ha ht hτ hgain hkFin hs hkD hkLarge hfloor hwire
    have hg' : 1/2 ≤ formatIndexSuccessProbability g := by
      change (2 : ℝ)^s*(A*(M+κ*formatIndexMSE S μ (f k))).toReal < 1/2 at hsuc
      linarith
    obtain ⟨g', hg'⟩ := format_index_error_remove g hg'
    have hβk := hβ g' hkN hg'
    have hdk : (0 : ℝ) < d k := by exact_mod_cast hkD
    have hv := div_le_div_of_nonneg_right hβk hdk.le
    push_cast at hv
    rw [add_div, mul_div_assoc β] at hv
    convert hv using 1
    ring
  have hT := (hr.mul_const (w : ℝ)).add hheader
  simp only [add_zero] at hT
  exact le_of_tendsto_of_tendsto (hratio.const_mul β) hT hwindow

#print axioms Network.format_resolution_rate_lower

end Network
