import Network.SourceVaryingProfile

namespace Network.Cantor.Varying.Profile
open Set Filter MeasureTheory
open scoped _root_.Topology

variable (P : Profile)

def after (l : ℕ) : Profile where
  ratio i := P.ratio (l+i)
  pos i := P.pos (l+i)
  sep i := P.sep (l+i)

theorem len_add (l j : ℕ) : P.len (l+j) = P.len l * (P.after l).len j := by
  unfold len after
  rw [Finset.prod_range_add]

theorem point_after (l : ℕ) (x : Bits) :
    P.point x = P.leftEnd x l + P.len l * (P.after l).point (fun i => x (l+i)) := by
  have ha : Tendsto (fun j : ℕ => P.leftEnd x (l+j)) atTop (𝓝 (P.point x)) :=
    (P.prefix_tendsto x).comp (show Tendsto (fun j : ℕ => l+j) atTop atTop from
      (tendsto_add_atTop_nat l).congr fun j => Nat.add_comm j l)
  have hb := (((P.after l).prefix_tendsto (fun i => x (l+i))).const_mul (P.len l)).const_add (P.leftEnd x l)
  apply tendsto_nhds_unique ha
  apply hb.congr
  intro j
  simp only [leftEnd,Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight,len_add,after]
  ring

theorem point_step (x : Bits) : P.point x =
    (1-P.ratio 0)*(x 0 : ℝ) + P.ratio 0*(P.after 1).point (Cantor.tail x) := by
  rw [P.point_after 1 x]
  simp only [leftEnd,Finset.sum_range_one,weight,len_zero,len_succ,one_mul]
  rw [mul_comm (1-P.ratio 0)]
  have h : (fun i => x (1+i)) = Cantor.tail x := funext fun i => congrArg x (Nat.add_comm 1 i)
  rw [h]

theorem point_bounds (x : Bits) : P.point x ∈ Icc (0:ℝ) 1 := by
  simpa [leftEnd] using P.point_interval x 0

theorem near_dyadic (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i < k, |P.ratio i - 1/2| ≤ δ) (x : Bits) :
    dist (P.point x) (Cantor.point (1/2) x) ≤ 2*δ+(1/2:ℝ)^k := by
  induction k generalizing P x with
  | zero =>
    have hp := P.point_bounds x
    have hd := Cantor.point_bounds (by norm_num : (0:ℝ) < 1/2) (by norm_num) x
    rw [Real.dist_eq,abs_le,pow_zero]
    exact ⟨by linarith [hp.1,hd.2],by linarith [hp.2,hd.1]⟩
  | succ k ih =>
    have htail := ih (P.after 1) (fun i hi => h (1+i) (by omega)) (Cantor.tail x)
    have hzero := h 0 (Nat.succ_pos _)
    have hb : (x 0 : ℝ) ≤ 1 := by exact_mod_cast (show (x 0).val ≤ 1 by omega)
    have hb' : 0 ≤ (x 0 : ℝ) := Nat.cast_nonneg _
    have ht := Cantor.point_bounds (by norm_num : (0:ℝ) < 1/2) (by norm_num) (Cantor.tail x)
    rw [P.point_step,Cantor.point_step (by norm_num : (0:ℝ) < 1/2) (by norm_num),Real.dist_eq]
    let a := P.ratio 0
    let z := (P.after 1).point (Cantor.tail x)
    let w := Cantor.point (1/2) (Cantor.tail x)
    let b := (x 0 : ℝ)
    change |(1-a)*b+a*z-((1-1/2)*b+(1/2)*w)| ≤ _
    rw [show (1-a)*b+a*z-((1-1/2)*b+(1/2)*w) = a*(z-w)+(a-1/2)*(w-b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (P.pos 0),← Real.dist_eq]
    have hbnd : |w-b| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hterm := (mul_le_of_le_one_right (abs_nonneg (a-1/2)) hbnd).trans hzero
    have hterm' : a * dist z w ≤ (1/2)*(2*δ+(1/2:ℝ)^k) :=
      mul_le_mul (P.sep 0).le htail dist_nonneg (by norm_num)
    rw [pow_succ']
    linarith

end Profile

theorem burst_zoom_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) (k : ℕ) (x : Bits) :
    dist (((burstProfile hr hr').after (k^3)).point x) (Cantor.point (1/2) x) ≤
       2*((1/2-r)/(((k^3:ℕ):ℝ)+1))+(1/2:ℝ)^k :=
  ((burstProfile hr hr').after (k^3)).near_dyadic k (div_nonneg (sub_nonneg.mpr hr'.le) (by positivity))
    (fun i hi => burst_near_half hr hr' k i hi) x

#print axioms Network.Cantor.Varying.burst_zoom_bound
end Network.Cantor.Varying
