import Article.Laws

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

theorem F_low {x : ℝ} (a : 0≤x) : x*(1-x)≤F x := by
  rcases a.eq_or_lt with d|d
  · simp [←d]
  rw [F_eq];nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos d) a]

theorem F_high {x : ℝ} (a : 0≤x) : F x ≤ 1-x := by
  rcases a.eq_or_lt with d|d
  · simp [←d]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr d)) a
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ d.ne'] at h
  rw [F_eq];linarith

theorem B_low {x : ℝ} (a : x≤1) : x*(1-x)≤B x := by
  have t := F_low (sub_nonneg.mpr a)
  rw [B_eq];linarith

theorem B_high {x : ℝ} (a : x≤1) : B x≤x := by
  have t := F_high (sub_nonneg.mpr a)
  rw [B_eq];linarith

def excess (d x : ℝ) := x * (Real.log d - Real.log x)
theorem excess_id (d x : ℝ) : F x = x*(-Real.log d)+excess d x := by
  rw [F_eq,excess];ring

theorem excess_nn {d x : ℝ} (a : 0≤x) (b : x≤d) : 0 ≤ excess d x := by
  rcases a.eq_or_lt with g|g
  · simp [excess,←g]
  exact mul_nonneg a (sub_nonneg.mpr (Real.log_le_log g b))

theorem log6 : Real.log 6 < 9/5 := by
  rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

theorem log128 {d : ℝ} (a : 0<d) (b : d≤1/128) : 392/81 < -Real.log d := by
  have k := Real.log_le_log a b
  rw [one_div,Real.log_inv,show (128:ℝ)=2^7 by norm_num,Real.log_pow] at k
  norm_num at k;linarith [Real.log_two_gt_d9]

theorem log2048 {d : ℝ} (a : 0<d) (b : d≤1/2048) : 7 < -Real.log d := by
  have k := Real.log_le_log a b
  rw [one_div,Real.log_inv,show (2048:ℝ)=2^11 by norm_num,Real.log_pow] at k
  norm_num at k;linarith [Real.log_two_gt_d9]

theorem excess_max {x d t : ℝ} (a : 0 ≤ x) (b : 0 < d) (u : 0 < t) :
    excess d x ≤ x*Real.log t + d/t-x := by
  rcases a.eq_or_lt with v|v
  · simpa [←v,excess] using (div_pos b u).le
  have k := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (div_pos b u) v)) a
  rw [Real.log_div (div_pos b u).ne' v.ne',Real.log_div b.ne' u.ne',
    mul_sub (a:=x) (c:=1),mul_div_cancel₀ _ v.ne'] at k
  unfold excess;linarith

theorem excess_bound {s : Finset E} {d t : ℝ} {x : E→ℝ} (a : ∀ e,0≤x e)
    (b : 0<d) (u : 0<t) (m : (s.card:ℝ)*d≤ t*(∑ e∈s,x e)) :
    ∑ e∈s,excess d (x e) ≤ (∑ e∈s,x e)*Real.log t := by
  have k := sum_le_sum (s:=s) (fun e _ => excess_max (a e) b u)
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,←mul_div_assoc] at k
  have v := (div_le_iff₀ u).mpr (m.trans_eq (mul_comm _ _))
  linarith

end
end MatchingEntropy
