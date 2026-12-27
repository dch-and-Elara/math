import Network.SourceResolution

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology

variable {K : Set ℝ} {p : ℕ} {ρ : ℝ}

theorem SourceDigits.local_prefix (S : SourceDigits K p ρ) (hl : 0 < ρ) (hu : ρ < 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ j : ℕ, S.c * ρ^(j+1) ≤ R ∧ ∀ x ∈ K, ∀ y ∈ K, dist y x ≤ R →
      SamePrefix (S.tag x) (S.tag y) j := by
  have hs := S.c_pos
  rcases le_total R S.c with h|h
  · obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos hR hs)
      ((div_le_one hs).mpr h) hl hu
    rw [lt_div_iff₀ hs,mul_comm] at hj
    rw [div_le_iff₀ hs,mul_comm] at hj'
    refine ⟨j,hj.le,fun x hx y hy hxy k hk => ?_⟩
    by_contra hn
    rw [dist_comm] at hxy
    have hd : ρ^j < ρ^k := by
      refine (pow_le_pow_of_le_one hl.le hu.le (Nat.succ_le_of_lt hk)).trans_lt ?_
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hl _) hu
    exact (mul_lt_mul_of_pos_left hd hs).not_ge
      ((S.lower x hx y hy k hn).trans (hxy.trans hj'))
  · exact ⟨0, by simpa using (mul_le_of_le_one_right hs.le hu.le).trans h,
      fun _ _ _ _ _ _ hk => (Nat.not_lt_zero _ hk).elim⟩

theorem SourceDigits.cover (S : SourceDigits K p ρ) (hl : 0 < ρ) (hu : ρ < 1)
    {a : ℝ} (ha : 0 ≤ a) (hp : (p : ℝ) = (1/ρ)^a) : AssouadCover K a := by
  classical
  have hs := S.c_pos
  let A := max 1 (S.C/(S.c*ρ))
  have hA : 1 ≤ A := le_max_left _ _
  have hA' := zero_lt_one.trans_le hA
  refine ⟨(p:ℝ)*A^a, by rw [hp]; positivity, fun x hx R r hr hR => ?_⟩
  have hR' := hr.trans hR
  obtain ⟨j,hj,hj'⟩ := S.local_prefix hl hu hR'
  have hd : S.C*ρ^j ≤ A*R := by
    have h := (div_le_iff₀ (mul_pos hs hl)).mp (le_max_right 1 (S.C/(S.c*ρ)))
    have h1 := mul_le_mul_of_nonneg_right h (pow_pos hl j).le
    rw [pow_succ] at hj
    linarith [mul_le_mul_of_nonneg_left hj hA'.le]
  have hr' : r ≤ A*R := hR.le.trans (le_mul_of_one_le_left hR'.le hA)
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one (div_pos hr (mul_pos hA' hR'))
    ((div_le_one (by positivity)).mpr hr') hl hu
  have hc : (1/ρ)^m ≤ A*(R/r) := by
    rw [div_pow,one_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hr,one_mul]
    rw [div_le_iff₀ (by positivity),mul_comm] at hm'
    exact hm'
  let w (z : ℝ) (i : Fin (m+1)) := S.tag z (j+i.val)
  let V := K ∩ Metric.closedBall x R
  let q (u : Fin (m+1) → Fin p) : ℝ :=
    if h : ∃ z ∈ V, w z = u then Classical.choose h else x
  refine ⟨Finset.univ.image q,?_,fun z hz => ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
      pow_succ,mul_comm _ (p:ℝ),mul_assoc,← Real.mul_rpow hA'.le (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [hp,← Real.rpow_mul_natCast (by positivity), mul_comm a, Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hc ha
  · have h : ∃ y ∈ V, w y = w z := ⟨z,hz,rfl⟩
    let y := Classical.choose h
    have hy : y ∈ V := (Classical.choose_spec h).1
    have he : w y = w z := (Classical.choose_spec h).2
    refine ⟨y,Finset.mem_image.mpr ⟨w z,Finset.mem_univ _,dite_eq_left h⟩,?_⟩
    have heq : SamePrefix (S.tag z) (S.tag y) (j+(m+1)) := by
      intro i hi
      by_cases hi' : i < j
      · exact (hj' x hx z hz.1 hz.2 i hi').symm.trans (hj' x hx y hy.1 hy.2 i hi')
      · have hh : S.tag y (j+(i-j)) = S.tag z (j+(i-j)) := congrFun he ⟨i-j,by omega⟩
        rwa [Nat.add_sub_of_le (by omega),eq_comm] at hh
    refine (S.upper _ hz.1 _ hy.1 _ heq).trans ?_
    rw [pow_add,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity)).mp hm).le

theorem SourceDigits.dimension_le (S : SourceDigits K p ρ) (hl : 0 < ρ) (hu : ρ < 1)
    {a : ℝ} (ha : 0 ≤ a) (hp : (p : ℝ) = (1/ρ)^a) : assouadDim K ≤ a :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨ha,S.cover hl hu ha hp⟩

#print axioms Network.SourceDigits.dimension_le
end Network
