import Network.FormatStreamCode

namespace Network

open Set Filter MeasureTheory Finset
open scoped _root_.Topology ENNReal NNReal

variable {s ℓ c : ℕ} {S : SideInfo s}

noncomputable def formatPrefixBlocks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : ℕ) [NeZero B] (d ℓ : ℕ) (ε : ℝ) (j : ℕ) : ℕ :=
  ⌈(d : ℝ) * (formatPrefixEntropy μ B (j+1) - formatPrefixEntropy μ B j + ε) / ℓ⌉₊

/-- The total on-wire bit count, including padding and raw-prefix parity. -/
theorem format_prefix_payload_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {B : ℕ} [NeZero B] {d ℓ : ℕ} (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (s c J : ℕ) :
    ((formatPacketOffset (fun j => formatPrefixBlocks μ B d ℓ ε j*c + d*s) J) : ℝ) ≤
      (c/ (ℓ : ℝ))*d*(formatPrefixEntropy μ B J + ε * J) + (c + (d : ℝ)*s)*J := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  let H (j : ℕ) := formatPrefixEntropy μ B j
  have hp (j : ℕ) :
      (formatPrefixBlocks μ B d ℓ ε j : ℝ) ≤ (d : ℝ)*(H (j+1)-H j+ε)/ℓ + 1 := by
    apply (Nat.ceil_lt_add_one ?_).le
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (formatPrefix_entropy_increment μ hμ B j).1 hε)) hℓ'.le
  have hc (j : ℕ) :
      (formatPrefixBlocks μ B d ℓ ε j : ℝ)*c + (d : ℝ)*s ≤
        (c / (ℓ : ℝ))*d*(H (j+1)-H j+ε) + (c + (d : ℝ)*s) := by
    have h := mul_le_mul_of_nonneg_right (hp j) (Nat.cast_nonneg c)
    linarith only [h,
      show (((d : ℝ)*(H (j+1)-H j+ε)/ℓ + 1)*c) =
        (c/(ℓ : ℝ))*d*(H (j+1)-H j+ε)+c by ring]
  unfold formatPacketOffset
  push_cast
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((c / (ℓ : ℝ))*d*(H (j+1)-H j+ε) + (c + (d : ℝ)*s)) :=
      Finset.sum_le_sum fun j _ => hc j
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show (∑ j ∈ Finset.range J, (H (j+1)-H j)) = H J from formatPrefix_entropy_telescope μ B J]
      ring

/-- A finite-horizon code from the actual source prefix law and a fixed exact
    binary code. All widths and the decoder gain are explicit. -/
theorem format_prefix_finite_code (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {B : ℕ} [NeZero B] (hB : 1 < B)
    {d b h : ℕ} (hd : 0 < d) (hb : 0 < b) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hsep : ((2^h : ℕ) : ℝ)/(1-((B : ℝ)⁻¹))*((B : ℝ)⁻¹) ≤ 1/2)
    (base : IndexBinary S ℓ c) (hbase : IndexExact Set.univ base)
    {ε : ℝ} (hε : 0 < ε) (J D : ℕ)
    (hslot : ∀ j ≤ J, formatPacketOffset
      (fun k => formatPrefixBlocks μ B d ℓ ε k*c+d*s) j ≤ (j+D)*(b*h)) :
    ∃ f : IndexCode S d b ℝ ℝ, Measurable f.send ∧
      EncoderBound f (((2^h : ℕ) : ℝ)/(1-((B : ℝ)⁻¹))) ∧
      DecoderGains f ⟨2*(B : ℝ)^(D+1), by positivity⟩ ∧
      formatIndexMSE S μ f ≤ ENNReal.ofReal ((((B : ℝ)⁻¹)^J)^2 +
        (J : ℝ)*s*(4*B/(d*(ε*Real.log 2)^2))) := by
  classical
  let blocks := formatPrefixBlocks μ B d ℓ ε
  let δ := ε * Real.log 2
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hδ : 0 < δ := mul_pos hε hlog
  let H (j : ℕ) := formatPrefixEntropy μ B j
  let r (j : ℕ) := (H (j+1)-H j+ε)*Real.log 2
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have ht (j : Fin J) : Real.exp (d*r j) ≤ (2 : ℝ)^(blocks j*ℓ) := by
    have he := (div_le_iff₀ hℓ').mp
      (Nat.le_ceil ((d : ℝ)*(H (j.val+1)-H j+ε)/ℓ))
    rw [show (2 : ℝ)^(blocks j*ℓ) = Real.exp ((blocks j*ℓ : ℕ)*Real.log 2) by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    push_cast
    change (d : ℝ)*(H (j.val+1)-H j+ε) ≤ (blocks j : ℝ)*ℓ at he
    have h' := mul_le_mul_of_nonneg_right he hlog.le
    dsimp [r]
    linarith only [h', show (d : ℝ) * ((H (j.val+1)-H j+ε)*Real.log 2) =
      (d : ℝ)*(H (j.val+1)-H j+ε)*Real.log 2 by ring]
  have hr (j : Fin J) : (formatPrefixEntropy μ B (j.val+1) - formatPrefixEntropy μ B j) *
      Real.log 2 + δ ≤ r j := by
    dsimp [r, H, δ]
    linarith
  choose E Bad hmeas hmass hGood using fun (j : Fin J) =>
    format_prefix_typical_table hμ B j d (blocks j*ℓ) hd hδ (hr j) (ht j)
  let ν := iidSource μ (fun _ : Fin s => d)
  let V : Set (Fin s → Block d) := Set.univ.pi (fun _ : Fin s => Set.univ.pi
    (fun _ : Fin d => Set.Icc (0 : ℝ) 1))
  let W : Set (Fin s → Block d) := ⋃ ji : Fin J × Fin s, Function.eval ji.2 ⁻¹' Bad ji.1
  let Good := V \ W
  have hVm : MeasurableSet V := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ =>
    measurableSet_Icc
  have hWm : MeasurableSet W := MeasurableSet.iUnion fun ji => measurable_pi_apply ji.2 (hmeas ji.1)
  have hV : ν Vᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [ae_supported_iid (d := fun _ : Fin s => d) measurableSet_Icc hμ] with x hx
    exact fun i _ k _ => hx i k
  have hBad : ν.real W ≤ (J : ℝ)*s*(4*B/(d*δ^2)) := calc
    _ ≤ ∑ ji : Fin J × Fin s, ν.real (Function.eval ji.2 ⁻¹' Bad ji.1) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin J × Fin s, 4*B/(d*δ^2) := by
      apply Finset.sum_le_sum
      intro ji _
      change (Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ))).real
        (Function.eval ji.2 ⁻¹' Bad ji.1) ≤ _
      rw [(measurePreserving_eval (fun _ : Fin s => Measure.pi (fun _ : Fin d => μ)) ji.2).measureReal_preimage (hmeas ji.1).nullMeasurableSet]
      exact hmass ji.1
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_mul]
  obtain ⟨f, hf, hR, hL, hterm, hI⟩ := format_index_prefix_stream hB hh hb
    hsep base hbase blocks J D hslot E Good (fun _ hx i k => hx.1 i (mem_univ i) k (mem_univ k))
    (fun j i x y hx hy hpre he => hGood j (x i) (y i)
      (fun k => hx.1 i (mem_univ i) k (mem_univ k))
      (fun k => hy.1 i (mem_univ i) k (mem_univ k))
      (fun hh => hx.2 (mem_iUnion.mpr ⟨(j,i),hh⟩))
      (fun hh => hy.2 (mem_iUnion.mpr ⟨(j,i),hh⟩)) hpre he)
  refine ⟨f, hf, hR, hL, ?_⟩
  have hA : ∀ x ∈ Good, ∀ i k, dist (f.decode i (f.send x, fun j => x j) k) (x i k) ≤
      ((B : ℝ)⁻¹)^J := by
    intro x hx i k
    rw [hterm x hx i k]
    exact formatPrefixRepresentative_error (NeZero.pos B) (hx.1 i (mem_univ i) k (mem_univ k))
  have hhM := formatMSE_from_accepted hμ f Good (hVm.diff hWm) (by positivity) hI hA
  have hsub : Goodᶜ ⊆ Vᶜ ∪ W := by
    intro x hx
    by_cases hh : x ∈ V
    · exact Or.inr (by by_contra hn; exact hx ⟨hh, hn⟩)
    · exact Or.inl hh
  have hh : ν Goodᶜ ≤ ENNReal.ofReal ((J : ℝ)*s*(4*B/(d*δ^2))) := by
    have he := (measure_mono (μ := ν) hsub).trans (measure_union_le Vᶜ W)
    rw [hV, zero_add] at he
    exact he.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν W) (by positivity)).mpr hBad)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hhM.trans (add_le_add_right hh _)

#print axioms Network.format_prefix_payload_bound
#print axioms Network.format_prefix_finite_code

end Network
