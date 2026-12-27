import Network.FormatScale

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology

noncomputable def formatUpperInfoDimension (μ : Measure ℝ) : ℝ :=
  limsup (fun a : ℝ => formatFloorEntropy μ a / Real.logb 2 a) atTop

private noncomputable def formatDyadicDepth (a : ℝ) : ℕ := Nat.log 2 ⌊a⌋₊

private theorem formatDyadicDepth_bounds {a : ℝ} (ha : 1 ≤ a) :
    (2:ℝ)^formatDyadicDepth a ≤ a ∧ a < 2*(2:ℝ)^formatDyadicDepth a := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hf : ⌊a⌋₊ ≠ 0 := by
    have ht : 1 ≤ ⌊a⌋₊ := (Nat.le_floor_iff ha').mpr (by simpa using ha)
    omega
  constructor
  · exact (show (2:ℝ)^formatDyadicDepth a ≤ (⌊a⌋₊ : ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 hf).trans (Nat.floor_le ha')
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊a⌋₊
    have hh : ((⌊a⌋₊ : ℕ) : ℝ) + 1 ≤ (2:ℝ)^(formatDyadicDepth a+1) := by
      exact_mod_cast h
    rw [pow_succ, mul_comm] at hh
    exact (Nat.lt_floor_add_one a).trans_le hh

private theorem formatDyadicDepth_tendsto : Tendsto formatDyadicDepth atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop ((2:ℝ)^n)] with a ha
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  exact Nat.le_log_of_pow_le (b := 2) (by decide) ((Nat.le_floor_iff (by linarith)).mpr (by
    push_cast
    exact ha))

private theorem format_dyadic_entropy_ratio_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) :
    0 ≤ formatPrefixEntropy μ 2 n / (n:ℝ) ∧ formatPrefixEntropy μ 2 n / (n:ℝ) ≤ 1 := by
  have hb := formatPrefixEntropy_dyadic_bounds μ hμ n
  refine ⟨div_nonneg hb.1 (Nat.cast_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n)).mpr (by simpa using hb.2)

/-- The limsup for all real resolutions, and the limsup along integer
    resolutions, both agree with the clipped dyadic prefix convention. -/
theorem format_upper_info_dimension (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    formatUpperInfoDimension μ = formatPrefixUpperDimension μ 2 ∧
    limsup (fun a : ℕ => formatFloorEntropy μ a / Real.logb 2 a) atTop =
      formatPrefixUpperDimension μ 2 := by
  let u (n : ℕ) := formatPrefixEntropy μ 2 n / (n:ℝ)
  let v (a : ℝ) := formatFloorEntropy μ a / Real.logb 2 a
  let K := Real.logb 2 4
  have hK : 0 ≤ K := (Real.logb_pos (by norm_num) (by norm_num)).le
  have hU : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of ⟨1, fun n => (format_dyadic_entropy_ratio_bounds hμ n).2⟩
  have hUc : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_le _ (fun n => (format_dyadic_entropy_ratio_bounds hμ n).1)
  have hε : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop K
  have hupper : ∀ᶠ a : ℝ in atTop, v a ≤ u (formatDyadicDepth a) + K/(formatDyadicDepth a:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℝ), formatDyadicDepth_tendsto.eventually (eventually_gt_atTop 0)] with a ha hn
    let n := formatDyadicDepth a
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨hlo,hhi⟩ := formatDyadicDepth_bounds ha
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hlo
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at hlog
    calc
      _ ≤ formatFloorEntropy μ a / (n:ℝ) :=
        div_le_div_of_nonneg_left (formatFloorEntropy_nonneg μ a) hn' hlog
      _ ≤ _ := by
        dsimp [u]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (format_floor_dyadic_entropy μ hμ n hlo hhi.le).1 hn'.le
  have hpow : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlower : ∀ᶠ n : ℕ in atTop, u n ≤ v ((2:ℝ)^n) + K/(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    dsimp [u,v]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (format_floor_dyadic_entropy μ hμ n le_rfl (by
      have hp : 0 ≤ (2:ℝ)^n := by positivity
      linarith)).2 hn'.le
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdyadic : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n < 2^n from Nat.lt_pow_self (by decide)).le) tendsto_id
  have hα : limsup u atTop = formatPrefixUpperDimension μ 2 := by
    simp only [formatPrefixUpperDimension, u, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]
  have hnonneg : ∀ᶠ a : ℝ in atTop, 0 ≤ v a := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    exact div_nonneg (formatFloorEntropy_nonneg μ a) (Real.logb_pos (by norm_num) ha).le
  have hvB : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) v := by
    refine ⟨1+1, ?_⟩
    change ∀ᶠ a : ℝ in atTop, v a ≤ 1+1
    filter_upwards [hupper, formatDyadicDepth_tendsto.eventually
      (hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))] with a ha hεa
    exact ha.trans (add_le_add (format_dyadic_entropy_ratio_bounds hμ _).2 hεa.le)
  have hcomp {ι : Type} {F : Filter ι} [NeBot F] (a : ι → ℝ) (ha : Tendsto a F atTop)
      (g : ℕ → ι) (hg : Tendsto g atTop F) (he : ∀ n, a (g n) = (2:ℝ)^n) :
      limsup (v ∘ a) F = limsup u atTop := by
    have hV : F.IsBoundedUnder (· ≤ ·) (v ∘ a) := by
      obtain ⟨C,hC⟩ := hvB
      exact ⟨C, ha.eventually hC⟩
    have hVc : F.IsCoboundedUnder (· ≤ ·) (v ∘ a) :=
      isCoboundedUnder_le_of_eventually_le F (ha.eventually hnonneg)
    apply le_antisymm
    · refine (limsup_le_iff' hVc hV).2 fun y hy => ?_
      obtain ⟨z,hz,hzy⟩ := exists_between hy
      have hh := ha.eventually hupper
      have hu := (formatDyadicDepth_tendsto.comp ha).eventually (eventually_lt_of_limsup_lt hz hU)
      have hE := (hε.comp (formatDyadicDepth_tendsto.comp ha)).eventually
        (gt_mem_nhds (sub_pos.mpr hzy))
      filter_upwards [hh, hu, hE] with i hi hzi hei
      change v (a i) ≤ y
      change u (formatDyadicDepth (a i)) < z at hzi
      change K / (formatDyadicDepth (a i):ℝ) < y-z at hei
      linarith only [hi, hzi, hei]
    · refine (limsup_le_iff' hUc hU).2 fun y hy => ?_
      obtain ⟨z,hz,hzy⟩ := exists_between hy
      have hv := hg.eventually (eventually_lt_of_limsup_lt hz hV)
      have hE := hε.eventually (gt_mem_nhds (sub_pos.mpr hzy))
      filter_upwards [hlower, hv, hE] with n hn hv hεn
      change v (a (g n)) < z at hv
      rw [he] at hv
      linarith only [hn, hv, hεn]
  constructor
  · exact (hcomp id tendsto_id (fun n => (2:ℝ)^n) hpow (fun _ => rfl)).trans hα
  · exact (hcomp (fun n : ℕ => (n:ℝ)) hNat (fun n => (2:ℕ)^n) hdyadic
      (fun n => by push_cast; rfl)).trans hα

#print axioms Network.format_upper_info_dimension

theorem format_prefix_radix_dimension (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) {m : ℕ} (hm : 0 < m) :
    formatPrefixUpperDimension μ (2^m) = formatPrefixUpperDimension μ 2 := by
  let u (n : ℕ) := formatPrefixEntropy μ 2 n / (n:ℝ)
  let q (n : ℕ) := n/m+1
  have hu n := format_dyadic_entropy_ratio_bounds hμ n
  have hlog : Real.logb 2 (2:ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hp : formatPrefixUpperDimension μ (2^m) = limsup (fun n => u (m*n)) atTop := by
    simp only [formatPrefixUpperDimension, formatPrefixEntropy_pow, u, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, hlog, mul_one, Nat.cast_mul, mul_comm]
  have hα : formatPrefixUpperDimension μ 2 = limsup u atTop := by
    simp only [formatPrefixUpperDimension, u, Nat.cast_ofNat, hlog, mul_one]
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop (j*m)] with n hn
    exact ((Nat.le_div_iff_mul_le hm).mpr hn).trans (Nat.le_succ _)
  have hmono : Monotone (fun n => formatPrefixEntropy μ 2 n) := monotone_nat_of_le_succ fun n =>
    sub_nonneg.mp (formatPrefix_entropy_increment μ hμ 2 n).1
  have hcmp : ∀ᶠ n : ℕ in atTop, u n ≤ u (m*q n) + (m:ℝ)/(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hq' : 0 < (m*q n : ℕ) := Nat.mul_pos hm (Nat.succ_pos _)
    have ha : n ≤ m*q n := by
      dsimp [q]
      rw [Nat.mul_add, mul_one]
      calc
        n = n%m + m*(n/m) := (Nat.mod_add_div n m).symm
        _ ≤ m*(n/m)+m := by
          rw [add_comm (n%m)]
          exact Nat.add_le_add_left (Nat.mod_lt n hm).le _
    have hb : m*q n ≤ n+m := by
      dsimp [q]
      rw [Nat.mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le n m) m
    have hb' : ((m*q n : ℕ):ℝ) ≤ n+m := by exact_mod_cast hb
    have hc := (hu (m*q n)).2
    have hle : formatPrefixEntropy μ 2 n ≤ u (m*q n) * (n:ℝ) + m := calc
      _ ≤ formatPrefixEntropy μ 2 (m*q n) := hmono ha
      _ = u (m*q n) * ((m*q n : ℕ):ℝ) := by
        dsimp [u]
        exact (div_mul_cancel₀ _ (by exact_mod_cast hq'.ne')).symm
      _ ≤ u (m*q n) * ((n:ℝ)+m) := mul_le_mul_of_nonneg_left hb' (hu _).1
      _ ≤ _ := by rw [mul_add]; linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)]
    apply (div_le_iff₀ hn').mpr
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    exact hle
  refine le_antisymm (formatPrefixUpper_pow_le μ hμ hm) ?_
  rw [hp, hα]
  refine (limsup_le_iff' (isCoboundedUnder_le_of_le _ (fun n => (hu n).1))
    (isBoundedUnder_of ⟨1, fun n => (hu n).2⟩)).2 fun y hy => ?_
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  have hZ := hq.eventually (eventually_lt_of_limsup_lt hz
    (isBoundedUnder_of ⟨1, fun n => (hu (m*n)).2⟩))
  have hE := (tendsto_natCast_atTop_atTop.const_div_atTop (m:ℝ)).eventually
    (gt_mem_nhds (sub_pos.mpr hzy))
  filter_upwards [hcmp,hZ,hE] with n hn hzn hεn
  linarith only [hn,hzn,hεn]

#print axioms Network.format_prefix_radix_dimension

end Network
