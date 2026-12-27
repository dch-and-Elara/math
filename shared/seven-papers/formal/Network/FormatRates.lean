import Network.FormatAchieve

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

variable {s ℓ c : ℕ} {S : SideInfo s}

/-- Decoder-only tight-source achievability at a specified radix and slot
    alphabet. The entropy budget is cumulative, and the same bounds on
    decoder gain and broadcast range apply to the entire sequence. -/
theorem format_prefix_achievable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {B h : ℕ} [NeZero B] (hB : 1 < B) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hsep : ((2^h : ℕ) : ℝ)/(1-((B : ℝ)⁻¹))*((B : ℝ)⁻¹) ≤ 1/2)
    (base : IndexBinary S ℓ c) (hbase : IndexExact Set.univ base)
    {a ε R : ℝ} (ha : formatPrefixUpperDimension μ B < a) (hε : 0 < ε)
    (hR : 0 < R)
    (hbudget : (c / (ℓ : ℝ)) * (a*Real.logb 2 B + ε) + s < R*h) :
    R ∈ FormatIndexRMSLimits S μ := by
  let ρ := (B : ℝ)⁻¹
  let β := (c : ℝ) / ℓ
  let σ := R*h
  let slope := β*(a*Real.logb 2 B + ε) + s
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
  have hσ : 0 < σ := by positivity
  have hgap : 0 < σ - slope := sub_pos.mpr hbudget
  have hβ : 0 ≤ β := by positivity
  obtain ⟨C, hC, hH⟩ := formatPrefix_budget μ hμ B hB ha
  let d₀ : ℕ := ⌈(c : ℝ)/(σ-slope)⌉₊ + 1
  let d (j : ℕ) := (j+1)^2 * d₀
  let b (j : ℕ) := ⌈R * d j⌉₊
  let D : ℕ := ⌈β*C/σ⌉₊
  have hd (j : ℕ) : 0 < d j := by dsimp [d, d₀]; positivity
  have hd' (j : ℕ) : (0 : ℝ) < d j := by exact_mod_cast hd j
  have hb (j : ℕ) : 0 < b j := by
    have hc := Nat.le_ceil (R * d j)
    by_contra! hn
    have : b j = 0 := by omega
    change R * d j ≤ (b j : ℝ) at hc
    rw [this, Nat.cast_zero] at hc
    exact (not_le_of_gt (mul_pos hR (hd' j))) hc
  have hdd (j : ℕ) : ((j+1 : ℕ) : ℝ)^2 ≤ d j := by
    have h0 : (1 : ℝ) ≤ d₀ := by exact_mod_cast (Nat.succ_pos _ : 0 < d₀)
    dsimp only [d]
    push_cast
    simpa [mul_one] using mul_le_mul_of_nonneg_left h0 (sq_nonneg ((j : ℝ)+1))
  have hdlim : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    have h := hdd j
    have h' : (j : ℝ) ≤ (d j : ℝ) := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      push_cast at h
      nlinarith
    exact_mod_cast h'
  have hrate : Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 R) := by
    have hc := (tendsto_natCast_atTop_atTop.comp hdlim).const_div_atTop (1 : ℝ)
    have hhi := hc.const_add R
    simp only [add_zero] at hhi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    · intro j
      exact (le_div_iff₀ (hd' j)).mpr (Nat.le_ceil _)
    · intro j
      change (b j : ℝ)/d j ≤ R+1/(d j : ℝ)
      apply (div_le_iff₀ (hd' j)).mpr
      rw [add_mul, div_mul_cancel₀ _ (hd' j).ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hR.le (hd' j).le)).le
  have hcap (j : ℕ) : (d j : ℝ)*σ ≤ (b j : ℝ)*h := by
    have he := mul_le_mul_of_nonneg_right (Nat.le_ceil (R*d j)) (Nat.cast_nonneg h)
    exact (show (d j : ℝ)*σ = R*d j*h by dsimp [σ]; ring).trans_le he
  have hslack (j : ℕ) : (c : ℝ) ≤ (d j : ℝ)*(σ-slope) := by
    have h0 : (c : ℝ)/(σ-slope) ≤ (d₀ : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [d₀]; push_cast; linarith)
    have hd0 : (d₀ : ℝ) ≤ d j := by
      dsimp only [d]
      push_cast
      apply le_mul_of_one_le_left (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact (show (c : ℝ) ≤ (d j : ℝ)*(σ-slope) from (div_le_iff₀ hgap).mp (h0.trans hd0))
  have hlat : β*C ≤ σ*(D : ℝ) := by
    have he := (div_le_iff₀ hσ).mp (Nat.le_ceil (β*C/σ))
    simpa only [D, mul_comm (⌈β*C/σ⌉₊ : ℝ) σ] using he
  have hslot (n j : ℕ) :
      formatPacketOffset (fun k => formatPrefixBlocks μ B (d n) ℓ ε k*c + d n*s) j ≤
        (j+D)*(b n*h) := by
    have hPayload := format_prefix_payload_bound μ hμ (B := B) (d := d n) (ℓ := ℓ) hℓ hε.le s c j
    have hn : (d n : ℝ) ≥ 0 := Nat.cast_nonneg _
    have hj : (j : ℝ) ≥ 0 := Nat.cast_nonneg _
    have he : ((formatPacketOffset (fun k => formatPrefixBlocks μ B (d n) ℓ ε k*c + d n*s) j : ℕ) : ℝ)
        ≤ ((j : ℝ)+(D : ℝ))*((b n : ℝ)*h) := calc
      _ ≤ β*(d n)*(formatPrefixEntropy μ B j + ε*j) + (c+(d n : ℝ)*s)*j := hPayload
      _ ≤ β*(d n)*(a*j*Real.logb 2 B + C + ε*j) + (c+(d n : ℝ)*s)*j :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hH j) le_rfl)
          (mul_nonneg hβ hn)) le_rfl
      _ = ((d n : ℝ)*slope + c)*j + (d n : ℝ)*(β*C) := by dsimp [slope]; ring
      _ ≤ ((d n : ℝ)*σ)*j + (d n : ℝ)*(σ*(D : ℝ)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ hj
          linarith only [hslack n,
            show (d n : ℝ)*(σ-slope) = (d n : ℝ)*σ-(d n : ℝ)*slope by ring]
        · exact mul_le_mul_of_nonneg_left hlat hn
      _ = ((j : ℝ)+(D : ℝ))*((d n : ℝ)*σ) := by ring
      _ ≤ ((j : ℝ)+(D : ℝ))*((b n : ℝ)*(h : ℝ)) :=
        mul_le_mul_of_nonneg_left (hcap n) (by positivity)
    exact_mod_cast he
  choose f hm hbound hgain herror using fun j =>
    format_prefix_finite_code μ hμ hB (hd j) (hb j) hh hℓ hsep base hbase
      (ε := ε) hε j D (fun k _ => hslot j k)
  refine ⟨((2^h : ℕ) : ℝ)/(1-ρ), ⟨2*(B : ℝ)^(D+1), by positivity⟩,
    d, b, f, by positivity, hd, hdlim, fun j => ⟨hm j, hbound j, hgain j⟩, ?_, hrate⟩
  let K := (s : ℝ)*(4*B)/(ε*Real.log 2)^2
  have hK : 0 ≤ K := by positivity
  have hterm (j : ℕ) : (j : ℝ)*s*(4*B/(d j*(ε*Real.log 2)^2)) ≤ K/((j : ℝ)+1) := by
    have hδ : 0 < (ε*Real.log 2)^2 := by positivity
    have hd2 := hdd j
    push_cast at hd2
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hratio : (j : ℝ) / d j ≤ 1/((j : ℝ)+1) := by
      apply (div_le_div_iff₀ (hd' j) (by positivity)).mpr
      nlinarith
    have he : (j : ℝ)*s*(4*B/(d j*(ε*Real.log 2)^2)) = K*((j : ℝ)/d j) := by
      dsimp [K]
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left hratio hK).trans_eq (by ring)
  have hKlim : Tendsto (fun j : ℕ => K/((j : ℝ)+1)) atTop (𝓝 0) := by
    apply ((tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)).congr
    intro j
    change K / ((j+1 : ℕ) : ℝ) = _
    push_cast
    rfl
  have ht : Tendsto (fun j : ℕ => (j : ℝ)*s*(4*B/(d j*(ε*Real.log 2)^2))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) hterm hKlim
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).pow 2
  have herr := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hp.add ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => zero_le) herror
  simpa [Function.comp_def, ρ] using herr

#print axioms Network.format_prefix_achievable

end Network
