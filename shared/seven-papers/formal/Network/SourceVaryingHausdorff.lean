import Network.SourceVaryingScale
import Network.SourceVaryingOverlap
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Network.Cantor.Varying.Profile
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped _root_.Topology ENNReal NNReal

variable (P : Profile) {a r : ℝ}

theorem hausdorff_upper {d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ n in atTop, (2:ℝ)^n * (P.len n)^d ≤ 1) : μH[d] P.carrier ≤ 1 := by
  let R (n : ℕ) := ENNReal.ofReal (P.len n)
  have ht : Tendsto R atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal P.len_tendsto
  have hdiam (n : ℕ) (w : Fin n → Fin 2) : Metric.ediam (P.cell n w) ≤ R n := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hcov (n : ℕ) : P.carrier ⊆ ⋃ w, P.cell n w := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨_,P.mem_own_cell x n⟩
  refine (hausdorffMeasure_le_liminf_sum d P.carrier R ht P.cell
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans ?_
  apply liminf_le_of_le
  · exact ⟨0,Eventually.of_forall fun _ => zero_le⟩
  · intro c hc
    obtain ⟨n,hn,hb⟩ := (hc.and h).exists
    refine hn.trans ?_
    calc
      _ ≤ ∑ _w : Fin n → Fin 2, (R n)^d := Finset.sum_le_sum fun w _ =>
        ENNReal.rpow_le_rpow (hdiam n w) hd.le
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat,R]
        rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_rpow_of_pos (P.len_pos n),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hb

theorem hausdorff_lower {d : ℝ} (hd : 0 < d) (hr : 0 < r) (hP : ∀ i, r ≤ P.ratio i)
    (h : ∀ᶠ n in atTop, ((1:ℝ)/2)^n ≤ (P.len n)^d) : μH[d] P.carrier ≠ 0 := by
  let _ := P.atomless
  let C := 2*(1/r+1)+2
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  let B := min (P.len j/2) (1/2)
  have hB : 0 < B := lt_min (by have := P.len_pos j; positivity) (by norm_num)
  let w := ENNReal.ofReal C⁻¹
  have hw : 0 < w := ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)
  have hineq : w • P.law ≤ μH[d] := by
    apply le_hausdorffMeasure d _ (ENNReal.ofReal B) (ENNReal.ofReal_pos.mpr hB)
    intro U hU
    rw [smul_apply,smul_eq_mul]
    rcases eq_or_ne (Metric.ediam U) 0 with hz | hz
    · rw [(Metric.ediam_eq_zero_iff.mp hz).measure_zero P.law,mul_zero]
      exact zero_le
    have hne : Metric.ediam U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
    let R := (Metric.ediam U).toReal
    have hR : 0 < R := ENNReal.toReal_pos hz hne
    have hRB : R ≤ B := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
      rwa [ENNReal.toReal_ofReal hB.le] at hh
    have hR' : R < 1 := hRB.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    let n := P.level R hR
    have hnj : j ≤ n := P.level_ge hR (hRB.trans_lt ((min_le_left _ _).trans_lt (by
      linarith [P.len_pos j])))
    obtain ⟨hl,hu⟩ := P.level_comparable hr hP hR hR'
    have hC' : 2*(R/P.len n+1)+2 ≤ C := by
      have hh : R/P.len n ≤ 1/r := (div_le_div_iff₀ (P.len_pos n) hr).mpr (by linarith)
      unfold C
      linarith
    have hUn : U.Nonempty := by
      by_contra hUe
      exact hz (by simp [Set.not_nonempty_iff_eq_empty.mp hUe])
    obtain ⟨x,hx⟩ := hUn
    have hsub : U ⊆ Metric.closedBall x R := by
      intro y hy
      rw [Metric.mem_closedBall,dist_edist]
      exact ENNReal.toReal_mono hne (Metric.edist_le_ediam_of_mem hy hx)
    have hp : ((2:ℝ≥0∞)⁻¹)^n ≤ (Metric.ediam U)^d := by
      have hh := ENNReal.ofReal_le_ofReal ((hj n hnj).trans (Real.rpow_le_rpow (P.len_pos n).le hu hd.le))
      rw [ENNReal.ofReal_pow (by positivity),one_div,ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_rpow_of_pos hR,ENNReal.ofReal_toReal hne] at hh
      exact hh
    calc
      _ ≤ w * (ENNReal.ofReal C * (Metric.ediam U)^d) :=
        mul_le_mul_right ((measure_mono hsub).trans ((P.ball_mass n x R hR.le).trans
          (mul_le_mul (ENNReal.ofReal_le_ofReal hC') hp zero_le zero_le))) _
      _ = _ := by dsimp only [w]; rw [← mul_assoc,ENNReal.ofReal_inv_of_pos hC,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top,one_mul]
  have hh := hineq P.carrier
  rw [smul_apply,smul_eq_mul,(prob_compl_eq_zero_iff P.compact.measurableSet).mp P.law_supported,mul_one] at hh
  exact (hw.trans_le hh).ne'

end Profile
end Network.Cantor.Varying
