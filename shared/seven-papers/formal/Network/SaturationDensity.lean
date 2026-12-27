import Network.FormatSaturationDAG
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

namespace Network

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped _root_.Topology ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]

private theorem saturation_secant_hit {K : Set V} {x : V}
    (h : Tendsto (fun r : ℝ => volume (Kᶜ ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0)) (v : V) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ (r : ℝ) (y : V), 0 < r ∧ r < ε ∧ y ∈ K ∧
      y ∈ closedBall (x + (r / (‖v‖+1)) • v) ((ε / (‖v‖+1))*r) ∧
      y ∈ closedBall x r := by
  let M := ‖v‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  let c : ℝ≥0∞ := ENNReal.ofReal (ε/M) ^ Module.finrank ℝ V
  have hc : 0 < c := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (div_pos hε hM)) _
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hbig : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
  obtain ⟨r,hr,hrε,hsmall⟩ :
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ volume (Kᶜ ∩ closedBall x r) / volume (closedBall x r) < c :=
    (hpos.and (hbig.and (h.eventually_lt_const hc))).exists
  let t := r/M
  let y₀ := x+t • v
  let B := closedBall y₀ ((ε/M)*r)
  have ht : 0 < t := div_pos hr hM
  have hradius : (ε/M)*r = ε*t := by dsimp [t]; ring
  have hR : t*M = r := div_mul_cancel₀ r hM.ne'
  have hB : B ⊆ closedBall x r := by
    intro y hy
    change dist y y₀ ≤ (ε/M)*r at hy
    change dist y x ≤ r
    have he : dist y₀ x = t * ‖v‖ := by
      simp [y₀,dist_eq_norm,norm_smul,abs_of_pos ht]
    calc
      dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ ε*t + t*‖v‖ := by
        rw [hradius] at hy
        rw [he]
        exact add_le_add_left hy _
      _ ≤ t*M := by
        dsimp [M]
        nlinarith [mul_le_mul_of_nonneg_right hε₁ ht.le]
      _ = r := hR
  have hmass : volume B = c * volume (closedBall x r) := by
    change volume (closedBall y₀ ((ε/M)*r)) = _
    rw [addHaar_closedBall' volume _ (by positivity),addHaar_closedBall' volume _ hr.le]
    rw [ENNReal.ofReal_pow (mul_nonneg (div_nonneg hε.le hM.le) hr.le),
      ENNReal.ofReal_pow hr.le, ENNReal.ofReal_mul (div_nonneg hε.le hM.le),mul_pow]
    simp only [c,mul_assoc]
  have hfinite : volume (closedBall x r) ≠ ∞ := (isCompact_closedBall x r).measure_lt_top.ne
  have hnonzero : volume (closedBall x r) ≠ 0 :=
    (ne_of_gt (measure_closedBall_pos volume x hr))
  by_contra hno
  have hdisj : B ⊆ Kᶜ ∩ closedBall x r := by
    intro y hy
    exact ⟨fun hyK => hno ⟨r,y,hr,hrε,hyK,hy,hB hy⟩,hB hy⟩
  have hle : c ≤ volume (Kᶜ ∩ closedBall x r) / volume (closedBall x r) := by
    calc
      c = volume B / volume (closedBall x r) := by
        rw [hmass,ENNReal.mul_div_cancel_right hnonzero hfinite]
      _ ≤ _ := ENNReal.div_le_div_right (measure_mono hdisj) _
  exact (not_lt_of_ge hle) hsmall

/-- Density of the complement at a point of the compact set tends to zero,
so every direction is approximated by scaled secants inside the set. -/
theorem saturation_all_secants {K : Set V} {x : V}
    (h : Tendsto (fun r : ℝ => volume (Kᶜ ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0)) : FormatAllSecants K x := by
  intro v
  let ε (n : ℕ) : ℝ := (1/2)^n
  have hε (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hε₁ (n : ℕ) : ε n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose r w hr hrε hw hdist hball using fun n => saturation_secant_hit h v (hε n) (hε₁ n)
  let M := ‖v‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let t (n : ℕ) := r n / M
  have ht n : 0 < t n := div_pos (hr n) hM
  have hrw (n : ℕ) : dist (w n) x ≤ ε n := (mem_closedBall.mp (hball n)).trans (hrε n).le
  refine ⟨w,fun n => (t n)⁻¹,hw,?_ ,?_⟩
  · rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hrw hεlim),
      Eventually.of_forall hw⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hεlim
    intro n
    rw [dist_eq_norm,show (t n)⁻¹ • (w n-x) - v = (t n)⁻¹ • (w n-(x+t n • v)) by
      rw [sub_add_eq_sub_sub,smul_sub ((t n)⁻¹) (w n - x),smul_smul,
        inv_mul_cancel₀ (ht n).ne',one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ht n))]
    have hd : ‖w n-(x+t n • v)‖ ≤ ε n*t n := by
      have h' : dist (w n) (x+t n • v) ≤ (ε n / M)*r n := hdist n
      rw [dist_eq_norm] at h'
      convert h' using 1; dsimp [t]; ring
    calc
      _ ≤ (t n)⁻¹ * (ε n*t n) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (ht n).le)
      _ = ε n := by field_simp [(ht n).ne']

theorem saturation_density (K : Set V) (hK : IsCompact K) :
    volume {x | x ∈ K ∧ ¬ FormatAllSecants K x} = 0 := by
  suffices h : ∀ᵐ x ∂(volume : Measure V), ¬ (x ∈ K ∧ ¬ FormatAllSecants K x) by
    simpa only [not_not] using (ae_iff.mp h)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure V) hK.measurableSet.compl] with x hx
  intro ⟨hxK,hbad⟩
  apply hbad
  apply saturation_all_secants
  have hx' : x ∉ Kᶜ := fun hn => hn hxK
  simpa only [indicator_of_notMem hx'] using hx

end Network
