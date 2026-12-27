import Network.FormatPureRMSTables
import Network.ChunkLimits

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} {G : Topology s n}

theorem format_pure_dyadic_achievable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) {v : ℝ}
    (hv : formatPrefixUpperDimension μ 2 < v) {u : Rate G} (hu : u ∈ DiscreteVanishingLimits G) :
    scaleSource G v⁻¹ u ∈ FormatPureRMSLimits P μ := by
  obtain ⟨d,b,N,f,hN,ht,herr,hu⟩ := hu
  let α := formatPrefixUpperDimension μ 2
  have hα : 0 ≤ α := (formatPrefixUpper_bounds μ hμ).1
  have hv₀ : 0 < v := hα.trans_lt hv
  let a := (α+v)/2
  have hva : α < a := by dsimp [a]; linarith only [hv]
  have hav : a < v := by dsimp [a]; linarith only [hv]
  have ha₀ : 0 < a := hα.trans_lt hva
  obtain ⟨h,hh⟩ := exists_nat_gt ((2*a+2*v)/(v-a))
  have hh₀ : 0 < h := Nat.cast_pos.mp ((div_pos (by positivity) (sub_pos.mpr hav)).trans hh)
  have hh₁ : 0 < (h:ℝ) := by exact_mod_cast hh₀
  let B := 2^(h+2)
  let M := 2^h
  let : NeZero B := ⟨pow_ne_zero _ (by decide)⟩
  have hB : 1 < B := one_lt_pow (by decide) (by omega)
  have hB' : 1 < (B:ℝ) := by exact_mod_cast hB
  let ρ := (B:ℝ)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hB')
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ hB'
  have hBM : (B:ℝ) = 4*(M:ℝ) := by dsimp [B,M]; push_cast; rw [pow_add]; ring
  have hM₀ : 0 < (M:ℝ) := by dsimp [M]; positivity
  have hρ₄ : ρ ≤ 1/4 := by
    change (B:ℝ)⁻¹ ≤ 1/4
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [hBM]
    have hM : (1:ℝ) ≤ M := by dsimp [M]; push_cast; exact one_le_pow₀ (by norm_num)
    linarith
  have hsep : (M:ℝ)/(1-ρ)*ρ ≤ 1/2 := by
    have hp : (M:ℝ)*ρ = 1/4 := by dsimp [ρ]; rw [hBM]; field_simp [hM₀.ne']
    rw [div_mul_eq_mul_div, hp]
    apply (div_le_iff₀ (by linarith : 0 < 1-ρ)).mpr
    linarith
  have hlogB : Real.logb 2 (B:ℝ) = (h:ℝ)+2 := by
    dsimp [B]
    push_cast
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    norm_cast
  have hslack : a*((h:ℝ)+2)/v+2 ≤ h := by
    have hx := (div_lt_iff₀ (sub_pos.mpr hav)).mp hh
    calc
      _ = (a*((h:ℝ)+2)+2*v)/v := by field_simp
      _ ≤ _ := (div_le_iff₀ hv₀).mpr (by nlinarith only [hx])
  obtain ⟨C,hC,hH⟩ := formatPrefix_budget μ hμ B hB
    ((formatPrefixUpper_pow_le μ hμ (show 0 < h+2 by omega)).trans_lt hva)
  let δ := v*Real.log 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hδ : 0 < δ := mul_pos hv₀ hlog
  let H (j : ℕ) := formatPrefixEntropy μ B j
  let r (j : ℕ) := (H (j+1)-H j+v)*Real.log 2
  let blocks (j : ℕ) := ⌈(H (j+1)-H j+v)/v⌉₊
  let D := ⌈C/(v*h)⌉₊
  have hnon (j : ℕ) : 0 ≤ H (j+1)-H j+v := add_nonneg (formatPrefix_entropy_increment μ hμ B j).1 hv₀.le
  have hslot (j : ℕ) : formatPacketOffset blocks j ≤ (j+D)*h := by
    have hDx : C/v ≤ (D:ℝ)*h := by
      rw [div_le_iff₀ hv₀]
      have he := (div_le_iff₀ (mul_pos hv₀ hh₁)).mp (Nat.le_ceil (C/(v*h)))
      nlinarith only [he]
    have hsum : (∑ k ∈ Finset.range j, (blocks k:ℝ)) ≤ H j/v + 2*j := calc
      _ ≤ ∑ k ∈ Finset.range j, ((H (k+1)-H k)/v+2) := Finset.sum_le_sum fun k _ => by
        have he := (Nat.ceil_lt_add_one (div_nonneg (hnon k) hv₀.le)).le
        change (blocks k:ℝ) ≤ _ at he
        rwa [add_div,div_self hv₀.ne',add_assoc,one_add_one_eq_two] at he
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_div,formatPrefix_entropy_telescope μ B,
          Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (j:ℝ)]
    have hHj : H j/v + 2*j ≤ (j:ℝ)*h+(D:ℝ)*h := calc
      _ ≤ (a*j*Real.logb 2 B + C)/v+2*j := add_le_add_left (div_le_div_of_nonneg_right (hH j) hv₀.le) _
      _ = (a*((h:ℝ)+2)/v+2)*j+C/v := by rw [hlogB]; ring
      _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg j)).trans_eq (mul_comm _ _)) hDx
    have hb' : ((formatPacketOffset blocks j : ℕ):ℝ) ≤ ((j+D : ℕ):ℝ)*h := by
      unfold formatPacketOffset
      push_cast
      rw [add_mul]
      exact hsum.trans hHj
    exact_mod_cast hb'
  let a' (j : ℕ) (i : Fin s) := spatialWidth v 1 (u.1 i) (d j i)
  have ha (i : Fin s) := spatialWidth_limit zero_lt_one hv₀ hN ht ((tendsto_pi_nhds.mp hu.fst_nhds) i)
  have hbits (j k : ℕ) (i : Fin s) : Real.exp (a' j i*r k) ≤ (2:ℝ)^(blocks k*d j i) := by
    rw [← Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 2^_),Real.log_pow]
    push_cast
    rw [show (a' j i:ℝ)*r k = ((a' j i:ℝ)*(H (k+1)-H k+v))*Real.log 2 by dsimp [r]; ring]
    apply mul_le_mul_of_nonneg_right _ hlog.le
    have h₁ : (a' j i:ℝ) ≤ (d j i:ℝ)/v := by simpa [a'] using spatialWidth_le hv₀ zero_lt_one (u.1 i) (d j i)
    have h₂ := Nat.le_ceil ((H (k+1)-H k+v)/v)
    change (a' j i:ℝ)*(H (k+1)-H k+v) ≤ (blocks k:ℝ)*(d j i:ℝ)
    calc
      _ ≤ (d j i/v)*(H (k+1)-H k+v) := mul_le_mul_of_nonneg_right h₁ (hnon k)
      _ = ((H (k+1)-H k+v)/v)*d j i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)
  let e (j : ℕ) := formatPurePrefixRisk B δ (a' j) + ((D+1)*h:ℕ)*binaryBlockError G (f j)
  have hrisk : Tendsto (fun j => formatPurePrefixRisk B δ (a' j)) atTop (𝓝 0) := by
    have hi (i : Fin s) : Tendsto (fun j => 4*(B:ℝ)/((a' j i:ℝ)*δ^2)) atTop (𝓝 0) := by
      rcases (ha i).1 with hz|hi
      · simp only [a',hz,Nat.cast_zero,zero_mul,div_zero,tendsto_const_nhds]
      · exact (((tendsto_natCast_atTop_atTop.comp hi).atTop_mul_const (by positivity : 0 < δ^2))).const_div_atTop _
    simpa only [formatPurePrefixRisk,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hi i)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,mul_zero,add_zero] using (hrisk.add (herr.const_mul (((D+1)*h:ℕ):ℝ)))
  obtain ⟨φ,hφ,heφ⟩ := vanishing_horizon e he
  have hR : 0 ≤ (M:ℝ)/(1-ρ) := by positivity
  have hwire (j : ℕ) (w : Fin n) (_ : G.demand w = none) : 2^(h*b j w) ≤ M^b j w := by
    rw [show M = 2^h from rfl, pow_mul]
  choose F hF hError using fun j => format_pure_prefix_horizon hμ P hB hsep (f (φ j)) hh₀
    (hwire (φ j)) j D blocks (fun k _ => hslot k) hδ r
    (fun k => by dsimp [r,δ]; rw [add_mul]) (hbits (φ j))
  have hrate : Tendsto (fun j => normalized G (a' j) (b j) (N j)) atTop (𝓝 (scaleSource G v⁻¹ u)) := by
    apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr fun i => by simpa only [div_one,normalized,scaleSource] using (ha i).2
    · exact hu.snd_nhds
  refine ⟨a' ∘ φ,b ∘ φ,N ∘ φ,(M:ℝ)/(1-ρ),fun _ => Real.toNNReal (2*max (ρ^D)⁻¹ ((M:ℝ)/(1-ρ))),
    F,hR,fun _ => hN _,ht.comp hφ,hF,?_,hrate.comp hφ⟩
  have hpay (j : ℕ) : ((formatPacketOffset blocks j):ℝ) ≤ (j+1)*(((D+1)*h:ℕ):ℝ) := by
    have h₀ : j+D ≤ (j+1)*(D+1) := by nlinarith
    exact_mod_cast ((hslot j).trans (Nat.mul_le_mul_right h h₀)).trans_eq (mul_assoc _ _ _)
  have hn (j : ℕ) : 0 ≤ binaryBlockError G (f (φ j)) := by unfold binaryBlockError; positivity
  have hcost (j : ℕ) : (j:ℝ)*formatPurePrefixRisk B δ (a' (φ j)) +
      (formatPacketOffset blocks j)*binaryBlockError G (f (φ j)) ≤ ((j+1:ℕ):ℝ)*e (φ j) := by
    unfold e
    rw [mul_add,← mul_assoc]
    push_cast at hpay ⊢
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun i _ => by positivity)
    · exact mul_le_mul_of_nonneg_right (hpay j) (hn j)
  have hP : Tendsto (fun j : ℕ => ENNReal.ofReal ((ρ^j)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,pow_zero,zero_pow (by decide : 2 ≠ 0)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).pow 2)
  have hQ : Tendsto (fun j : ℕ => ENNReal.ofReal (((j+1:ℕ):ℝ)*e (φ j))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp heφ
  have hU := ENNReal.Tendsto.const_mul (a := (n:ℝ≥0∞)) (hP.add hQ) (Or.inr (by finiteness))
  simp only [add_zero,mul_zero] at hU
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le)
  intro j
  exact (hError j).trans (mul_le_mul_right (add_le_add_right (ENNReal.ofReal_le_ofReal (hcost j)) _) _)

end Network
