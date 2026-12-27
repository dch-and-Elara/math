import Network.SourceVaryingCantor
import Network.SourceSparse

namespace Network.Cantor.Varying
open Filter Finset
open scoped _root_.Topology Classical

noncomputable def burstRatio (r : ℝ) (i : ℕ) : ℝ :=
  if burst i then 1/2 - (1/2-r)/((i:ℝ)+1) else r

theorem burstRatio_ge {r : ℝ} (hr : r < 1/2) (i : ℕ) : r ≤ burstRatio r i := by
  unfold burstRatio
  split
  · have h : (1/2-r)/((i:ℝ)+1) ≤ 1/2-r :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith
  · exact le_rfl

theorem burstRatio_lt {r : ℝ} (hr : r < 1/2) (i : ℕ) : burstRatio r i < 1/2 := by
  unfold burstRatio
  split
  · exact sub_lt_self _ (div_pos (sub_pos.mpr hr) (by positivity))
  · exact hr

noncomputable def burstProfile {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) : Profile where
  ratio := burstRatio r
  pos i := hr.trans_le (burstRatio_ge hr' i)
  sep := burstRatio_lt hr'

theorem burst_length_log {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    Tendsto (fun n : ℕ => Real.log ((burstProfile hr hr').len n)/n) atTop (𝓝 (Real.log r)) := by
  let P := burstProfile hr hr'
  let e (n : ℕ) := (∑ i ∈ Finset.range n, (Real.log (P.ratio i) - Real.log r)) / n
  have helo (n : ℕ) : 0 ≤ e n := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.log_le_log hr (burstRatio_ge hr' i))
  have hehi (n : ℕ) : e n ≤ (Real.log (1/2)-Real.log r)*(((bursts n).card:ℝ)/n) := by
    unfold e
    rw [← mul_div_assoc,mul_comm _ ((bursts n).card:ℝ)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i ∈ Finset.range n, if burst i then Real.log (1/2)-Real.log r else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : burst i
        · rw [ite_eq_left hi]
          exact sub_le_sub_right (Real.log_le_log (P.pos i) (P.sep i).le) _
        · simp [P,burstProfile,burstRatio,hi]
      _ = _ := by rw [← Finset.sum_filter,bursts,Finset.sum_const,nsmul_eq_mul]
  have helim := squeeze_zero helo hehi (by simpa using bursts_density.const_mul (Real.log (1/2)-Real.log r))
  have hlim := helim.const_add (Real.log r)
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show P.len n = ∏ i ∈ Finset.range n, P.ratio i from rfl,
    Real.log_prod (fun i _ => (P.pos i).ne')]
  unfold e
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hn']
  ring

theorem burst_near_half {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) (k i : ℕ) (hi : i < k) :
    |(burstProfile hr hr').ratio (k^3+i) - 1/2| ≤ (1/2-r)/(((k^3:ℕ):ℝ)+1) := by
  change |burstRatio r (k^3+i) - 1/2| ≤ _
  rw [burstRatio,ite_eq_left (show burst (k^3+i) from ⟨k,i,hi,rfl⟩)]
  have hpos : 0 < (1/2-r)/(((k^3+i:ℕ):ℝ)+1) := by positivity
  rw [show (1/2 - (1/2-r)/(((k^3+i:ℕ):ℝ)+1) - 1/2) =
    -((1/2-r)/(((k^3+i:ℕ):ℝ)+1)) by ring,abs_neg,abs_of_pos hpos]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hr'.le) (by positivity)
    (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_right (k^3) i))

#print axioms Network.Cantor.Varying.burst_length_log
end Network.Cantor.Varying
