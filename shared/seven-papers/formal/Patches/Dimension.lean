import Patches.Cover
import Network.Regions

namespace Network.Gaps
open Set

theorem hole_dim {K : Set ℝ} {ε : ℝ} (he : 0 < ε) (hole : Missing K ε) :
    assouadDim K < 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1:ℝ) (2 / ε))
  have hm' : (1:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmN : 1 < m := by exact_mod_cast hm'
  have hε : 2 ≤ m * ε := ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hm)).le
  have hp : (0:ℝ) < m := by positivity
  have hl : 0 < Real.log m := Real.log_pos hm'
  have hq : 1 ≤ (↑(m-1) : ℝ) := by exact_mod_cast (show 1 ≤ m-1 by omega)
  have hq' : 0 < (↑(m-1) : ℝ) := by linarith
  let u := Real.log (↑(m-1) : ℝ) / Real.log m
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hq) hl.le
  have hu' : u < 1 := by
    unfold u
    rw [div_lt_one hl]
    apply Real.log_lt_log hq'
    exact_mod_cast (show m-1 < m by omega)
  have huM : (m:ℝ)^u = ↑(m-1) := by
    rw [Real.rpow_def_of_pos hp,show Real.log m * u = Real.log (↑(m-1) : ℝ) from
      mul_div_cancel₀ _ hl.ne',Real.exp_log hq']
  have hcover : AssouadCover K u := by
    refine ⟨↑(m-1),hq',?_⟩
    intro a _ R r hr hR
    have hpR : 0 < R := hr.trans hR
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hr).mpr hR.le) hm'
    obtain ⟨C,hC,hb⟩ := iter_cover hole m hmN hε (n+1) a R hpR
    refine ⟨C,?_,?_⟩
    · calc
        _ ≤ (↑(m-1) : ℝ)^(n+1) := by exact_mod_cast hC
        _ = (↑(m-1) : ℝ) * ((m:ℝ)^n)^u := by
          rw [pow_succ',← Real.rpow_natCast_mul hp.le, mul_comm (n:ℝ),
            Real.rpow_mul_natCast hp.le,huM]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hu) hq'.le
    · intro z hz
      obtain ⟨w,hw,hzw⟩ := hb z hz.1 (Metric.mem_closedBall.mp hz.2)
      refine ⟨w,hw,hzw.trans ?_⟩
      rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)^(n+1)),mul_comm]
      exact ((div_lt_iff₀ hr).mp hn').le
  refine lt_of_le_of_lt (csInf_le ?_ (show u ∈ {x : ℝ | 0 ≤ x ∧ AssouadCover K x} from
    ⟨hu,hcover⟩)) hu'
  exact ⟨0,fun _ h => h.1⟩

theorem interval_of_one (K : Set ℝ) (hd : assouadDim K = 1) :
    IntervalWeakApproximation K := by
  intro ε he
  by_contra h
  push Not at h
  exact (hole_dim (K:=K) he h).ne hd

end Network.Gaps

namespace Network
variable {s n : ℕ} (G : Topology s n)

theorem dimension_one_region {K : Set ℝ} (hne : K.Nonempty) (hc : IsCompact K)
    (hd : assouadDim K = 1) : ExactRegion G K = LinearRegion G :=
  assouad_one_region G (fun S _ _ h => Gaps.interval_of_one S h) hne hc hd

#print axioms Gaps.interval_of_one
#print axioms dimension_one_region
end Network
