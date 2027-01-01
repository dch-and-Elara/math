import Article.Fourier

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

def wave (q : ℕ) (b z : ℂ) := ∑ k∈range q,(z/b)^k

theorem peak (a : On z) (c : On b) (d : q*‖z-b‖ ≤ 1/3) :
    (5/6:ℝ)*q ≤ ‖wave q b z‖ := by
  have t : ‖wave q b z - (q:ℂ)‖ ≤ (q:ℝ)/6 := by
    have m : wave q b z - (q:ℂ) = ∑ k∈range q, ((z/b)^k-1) := by
      simp [sum_sub_distrib,wave]
    rw [m]
    refine (norm_sum_le _ _).trans ?_
    have h (k) (_ : k∈range q) : ‖(z/b)^k-1‖ ≤ k*‖z-b‖ := by
      simpa only [c.div_one,one_pow] using (a.div c).diff On.one k
    refine (sum_le_sum h).trans ?_
    rw [←sum_mul]
    have g : (∑ i∈range q,(i:ℝ))*2=(q:ℝ)*(q-1) := by
      clear d m h
      induction q with
      | zero => simp
      | succ q ih => rw [sum_range_succ,Nat.cast_succ];linarith
    linarith [congrArg (· * ‖z-b‖) g,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) q),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (norm_nonneg (z-b))]
  have h := norm_sub_norm_le (q:ℂ) (wave q b z)
  rw [norm_sub_rev,Complex.norm_natCast] at h
  linarith

theorem moment_pair (a : UnitVec v) (m : Moment q ε v) (c : On b)
    {k l : ℕ} (u : k<q) (t : l<k) :
    ‖∑ i,(v i/b)^k*conj ((v i/b)^l)‖ ≤ ε := by
  have j (i) : (v i/b)^k*conj ((v i/b)^l)=v i^(k-l)/b^(k-l) := by
    rw [(((a i).div c).pow l).star,←pow_sub₀ _ ((a i).div c).nz t.le,div_pow]
  simp only [j,←Finset.sum_div,(c.pow (k-l)).quotient]
  exact m _ (by omega) (by omega)

theorem gram_wave (a : UnitVec v) (m : Moment q ε v) (e : 0≤ε) (c : On b)
    {k l : ℕ} (u : k<q) (w : l<q) :
    (∑ i,(v i/b)^k*conj ((v i/b)^l)).re ≤ ε+(if k=l then (Fintype.card I:ℝ) else 0) := by
  split
  next t =>
    subst l
    have h (i) : (v i/b)^k*conj ((v i/b)^k)=1 := by
      rw [(((a i).div c).pow k).star,mul_inv_cancel₀ (((a i).div c).pow k).nz]
    simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one,Complex.natCast_re];linarith
  next t =>
    rw [add_zero]
    refine (Complex.re_le_norm _).trans ?_
    rcases lt_or_gt_of_ne t with h|h
    · rw [←Complex.norm_conj,map_sum]
      have d (i) : conj ((v i/b)^k*conj ((v i/b)^l))=(v i/b)^l*conj ((v i/b)^k) := by rw [map_mul,starRingEnd_self_apply,mul_comm]
      simp only [d];exact moment_pair a m c w h
    exact moment_pair a m c u h

theorem energy (a : UnitVec v) (m : Moment q ε v) (e : 0≤ε) (c : On b) :
    (∑ i,‖wave q b (v i)‖^2) ≤ (q:ℝ)*(q*ε+Fintype.card I) := by
  have eq (i) : ‖wave q b (v i)‖^2 =
      ∑ k∈range q,∑ l∈range q, ((v i/b)^k*conj ((v i/b)^l)).re := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.ofReal_re (Complex.normSq _),←Complex.mul_conj]
    simp only [wave,map_sum,sum_mul,Finset.mul_sum,Complex.re_sum]
    rw [sum_comm]
  simp only [eq]
  rw [sum_comm]
  have t (k) (h : k∈range q) :
      (∑ i,∑ l∈range q, ((v i/b)^k*conj ((v i/b)^l)).re) ≤ q*ε+Fintype.card I := by
    rw [sum_comm]
    have g := sum_le_sum (s:=range q) (fun l hl =>
      gram_wave a m e c (mem_range.mp h) (mem_range.mp hl))
    simp only [Complex.re_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      sum_ite_eq,h,↓reduceIte] at g
    exact g
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum t

end
end PhasePowers
