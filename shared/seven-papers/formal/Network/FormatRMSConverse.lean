import Network.FormatConverseMesh
import Network.FormatUpper

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

variable {s : ℕ} {S : SideInfo s}

private theorem format_entropy_penalty (n : ℕ) :
    (2 / ((n : ℝ)+1)) * Real.log (((2*2^n+1 : ℕ) : ℝ)+1) ≤ 4 * Real.log 2 := by
  have harg : (((2*2^n+1 : ℕ) : ℝ)+1) ≤ (2 : ℝ)^(n+2) := by
    push_cast
    rw [pow_add]
    have hp : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
    norm_num
    linarith
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_pow, Nat.cast_add] at hlog
  calc
    _ ≤ (2 / ((n : ℝ)+1)) * (((n+2 : ℕ) : ℝ) * Real.log 2) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add] using hlog) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, div_mul_eq_mul_div]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      apply (div_le_iff₀ (by positivity)).mpr
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith

private theorem format_dyadic_resolution_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (hs : 0 < s) {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ0 : 0 ≤ β)
    {R : ℝ} (hR : 0 ≤ R) (L : NNReal) {d b : ℕ → ℕ}
    (f : ∀ k, IndexCode S (d k) (b k) ℝ ℝ) (hd : Tendsto d atTop atTop)
    (hf : ∀ k, Measurable (f k).send ∧ EncoderBound (f k) R ∧ DecoderGains (f k) L)
    (he : Tendsto (fun k => formatIndexMSE S μ (f k)) atTop (𝓝 0))
    (hr : Tendsto (fun k => (b k : ℝ)/d k) atTop (𝓝 ρ))
    (hβ : ∀ {d b} (g : IndexBinary S d b), 0 < d → IndexExact univ g → β*d ≤ b)
    {C : ℕ} (hC : 8*R*((L : ℝ)+1)+3 ≤ C) (n : ℕ)
    (hn : (2:ℝ)^s*s/((n:ℝ)+1) < 1/2) :
    β * (formatPrefixEntropy μ 2 n - (5+6/Real.log 2)) ≤
      ρ * ((n + 2*Nat.clog 2 (n+1) + Nat.clog 2 C : ℕ) : ℝ) := by
  let a := ((2 : ℝ)^n)⁻¹
  let q := (n+1)^2
  let t := a / (2 * ((n:ℝ)+1)^2)
  let τ := 1 / ((n:ℝ)+1)
  let u := formatPrefixEntropy μ 2 n - (5+6/Real.log 2)
  by_cases hu : 0 < u
  · have ha : 0 < a := by dsimp [a]; positivity
    have ht : 0 < t := by dsimp [t]; positivity
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hq : 0 < q := by dsimp [q]; positivity
    have hmargin : 2*t ≤ a/q := by
      dsimp [t,q]
      push_cast
      have hn' : (0:ℝ) < (n:ℝ)+1 := by positivity
      field_simp
      exact le_rfl
    obtain ⟨j, hj⟩ := format_shift_exists μ ha hq hmargin
    let c := a * j.val/q
    have hc : c ∈ Icc 0 a := by
      refine ⟨by dsimp [c]; positivity, ?_⟩
      apply (div_le_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) ha.le
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hH := format_shifted_entropy_lower μ hμ n hc
    have hH' := (le_div_iff₀ hlog).mp (show formatPrefixEntropy μ 2 n - 1 ≤
        shannon (atomMass μ (formatFiniteShift (2^n) c a)) / Real.log 2 from sub_le_iff_le_add.mpr (by
      simpa only [shannonBits] using hH))
    have hbits : u*Real.log 2 ≤ shannon (atomMass μ (formatFiniteShift (2^n) c a)) -
        6 - (2*τ)*Real.log (((2*2^n+1 : ℕ) : ℝ)+1) := by
      have hp := format_entropy_penalty n
      have hτ' : 2*τ = 2 / ((n:ℝ)+1) := by dsimp [τ]; ring
      rw [hτ']
      dsimp [u]
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hlog.ne']
      linarith only [hH', hp]
    have hBoundary : (2 : ℝ)^s * ((s : ℝ)/τ) * μ.real {x | ¬ FormatCellMargin c a t x} < 1/2 := by
      calc
        _ ≤ (2 : ℝ)^s * ((s : ℝ)/τ) * (1/(q:ℝ)) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
        _ = (2:ℝ)^s*s/((n:ℝ)+1) := by
          dsimp [τ,q]
          push_cast
          have hn' : (0:ℝ) < (n:ℝ)+1 := by positivity
          field_simp
        _ < _ := hn
    have hη : 0 < formatConverseMesh n L := by unfold formatConverseMesh; positivity
    have hgain : (L : ℝ)*formatConverseMesh n L ≤ t/2 := by
      change (L : ℝ)*(t / (2*((L:ℝ)+1))) ≤ t/2
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [ht]
    exact (format_resolution_rate_lower hμ hs f hd hf he hr hβ hη ha ht hτ hgain hu
      (2^n) hbits hBoundary).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast format_mesh_wire_bound hR L hC n) hρ)
  · exact (mul_nonpos_of_nonneg_of_nonpos hβ0 (le_of_not_gt hu)).trans (by positivity)

theorem format_dyadic_converse {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (hs : 0 < s) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ {d b} (g : IndexBinary S d b), 0 < d → IndexExact univ g → β*d ≤ b) :
    FormatIndexRMSRegion S μ ⊆ Ici (formatPrefixUpperDimension μ 2 * β) := by
  apply closure_minimal _ isClosed_Ici
  rintro ρ ⟨R, L, d, b, f, hR, _, hd, hf, he, hr⟩
  have hρ : 0 ≤ ρ := le_of_tendsto_of_tendsto tendsto_const_nhds hr
    (Eventually.of_forall fun _ => by positivity)
  change formatPrefixUpperDimension μ 2 * β ≤ ρ
  rcases hβ0.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hρ
  obtain ⟨C, hC⟩ := exists_nat_gt (8*R*((L : ℝ)+1)+3)
  let W (n : ℕ) := n + 2*Nat.clog 2 (n+1) + Nat.clog 2 C
  let K : ℝ := 5+6/Real.log 2
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hN
  have hsmall := hN'.const_div_atTop ((2:ℝ)^s*s)
  have hbound : ∀ᶠ n : ℕ in atTop,
      β * (formatPrefixEntropy μ 2 n - K) ≤ ρ * (W n : ℝ) := by
    filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    exact format_dyadic_resolution_lower hμ hs hρ hβ0 hR L f hd hf he hr hβ hC.le n hn
  have hW : Tendsto (fun n : ℕ => (W n : ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have hratio := (hN.const_div_atTop (1:ℝ)).const_add 1
    have ht := (format_mesh_overhead_negligible C).mul hratio
    simp only [add_zero, mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn'' : 0 < (n : ℝ)+1 := by positivity
    change (W n : ℝ)/((n:ℝ)+1) * (1 + 1/(n:ℝ)) = _
    field_simp
  have hlimit := ((hW.const_mul (ρ/β)).add (hN.const_div_atTop K))
  simp only [mul_one, add_zero] at hlimit
  let v (n : ℕ) := formatPrefixEntropy μ 2 n / (n:ℝ)
  have hv (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
    have hb := formatPrefixEntropy_dyadic_bounds μ hμ n
    refine ⟨div_nonneg hb.1 (Nat.cast_nonneg _), ?_⟩
    by_cases hn : n = 0
    · simp [v, hn]
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n)).mpr (by simpa using hb.2)
  have hle : ∀ᶠ n : ℕ in atTop, v n ≤ (ρ/β)*((W n : ℝ)/(n:ℝ)) + K/(n:ℝ) := by
    filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    have hd' : 0 < (n:ℝ) := by exact_mod_cast hn'
    have hb := (le_div_iff₀ hpos).mpr (show (formatPrefixEntropy μ 2 n - K)*β ≤ ρ*(W n:ℝ) by
      simpa only [mul_comm β] using hn)
    apply (div_le_iff₀ hd').mpr
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd'.ne', div_mul_eq_mul_div]
    linarith only [hb]
  have hsup : limsup v atTop ≤ ρ/β :=
    (limsup_le_iff' (isCoboundedUnder_le_of_le _ (fun n => (hv n).1))
      (isBoundedUnder_of ⟨1, fun n => (hv n).2⟩)).2 fun y hy =>
        (hle.and (hlimit.eventually (gt_mem_nhds hy))).mono fun _ hh => (hh.1.trans_lt hh.2).le
  apply (le_div_iff₀ hpos).mp
  simpa only [formatPrefixUpperDimension, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    mul_one, v] using hsup

#print axioms Network.format_dyadic_converse

end Network
