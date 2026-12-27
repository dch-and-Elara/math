import Network.SourceVectorHoles

namespace Network.VectorSource
open Set Finset Filter
variable {m t : ℕ} {K : Set (Block m)}

/-- Iterated sup cubes with at least one entire child missing at each step. -/
theorem iterated_cover (ht : 1 < t)
    (hh : ∀ c : Block m, ∀ R : ℝ, 0 < R →
      ∃ a : Fin m → Fin t, ∀ z ∈ K, R/t < dist z (cube c R a))
    (j : ℕ) (c : Block m) {R : ℝ} (hR : 0 < R) :
    ∃ C : Finset (Block m), C.card ≤ (t^m-1)^j ∧
      ∀ z ∈ K, dist z c ≤ R → ∃ b ∈ C, dist z b ≤ R/t^j := by
  classical
  induction j generalizing c R with
  | zero => exact ⟨{c},by simp,fun z _ hz => ⟨c,by simp,by simpa using hz⟩⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := hh c R hR
    have hr : 0 < R/t := by positivity
    choose f hf hc using fun i : Fin m → Fin t => ih (cube c R i) hr
    let S := Finset.univ.erase a
    refine ⟨S.biUnion f,?_,?_⟩
    · refine card_biUnion_le.trans ((sum_le_sum fun i _ => hf i).trans ?_)
      rw [sum_const,smul_eq_mul,pow_succ',show S.card = t^m-1 by simp [S,card_erase_of_mem]]
    · intro z hz hzc
      obtain ⟨i,hi⟩ := tile ht hR hzc
      have hne : i ≠ a := fun he => (ha z hz).not_ge (he ▸ hi)
      obtain ⟨b,hb,hzb⟩ := hc i z hz hi
      exact ⟨b,mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hne,mem_univ _⟩,hb⟩,
        by rwa [pow_succ',← div_div]⟩

set_option maxHeartbeats 1300000 in
theorem full_patches (hm : 0 < m) (hd : assouadDim K = m) : FinePatches K := by
  by_contra hn
  obtain ⟨t,ht,hh⟩ := hole_of_no_patches hn
  let B := t^m-1
  let u := Real.logb t B
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans ht'
  have hb : 1 < t^m := one_lt_pow₀ ht hm.ne'
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by unfold B; omega)
  have hB₀ := zero_lt_one.trans_le hB
  have hu : 0 ≤ u := Real.logb_nonneg ht' hB
  have he : (t:ℝ)^u = B := Real.rpow_logb ht₀ ht'.ne' hB₀
  have hlu : u < m := by
    apply (Real.logb_lt_iff_lt_rpow ht' hB₀).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (show B < t^m by unfold B; omega)
  have hcover : AssouadCover K u := by
    refine ⟨B,hB₀,fun x _ R r hr hR => ?_⟩
    let j := ⌈Real.logb t (R/r)⌉₊
    have hy : 1 < R/r := (one_lt_div hr).mpr hR
    have hy₀ := zero_lt_one.trans hy
    have hle : R/r ≤ (t:ℝ)^j := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow ht' hy₀).mp (Nat.le_ceil _)
    have hlt : (t:ℝ)^j ≤ t*(R/r) := by
      rw [← Real.rpow_natCast]
      have h := Real.rpow_le_rpow_of_exponent_le ht'.le
        (Nat.ceil_lt_add_one (Real.logb_nonneg ht' hy.le)).le
      rwa [Real.rpow_add ht₀,Real.rpow_logb ht₀ ht'.ne' hy₀,Real.rpow_one,mul_comm (R/r)] at h
    obtain ⟨C,hc,hz⟩ := iterated_cover ht hh j x (hr.trans hR)
    refine ⟨C,?_,fun z h => ?_⟩
    · have hx := Real.rpow_le_rpow (by positivity) hlt hu
      rw [Real.mul_rpow ht₀.le hy₀.le,← Real.rpow_natCast_mul ht₀.le,
        mul_comm (j:ℝ),Real.rpow_mul_natCast ht₀.le,he] at hx
      exact (show (C.card:ℝ) ≤ (B:ℝ)^j by exact_mod_cast hc).trans hx
    · obtain ⟨b,hb',hz'⟩ := hz z h.1 h.2
      exact ⟨b,hb',hz'.trans ((div_le_iff₀ (by positivity : (0:ℝ) < t^j)).mpr
        (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hle))⟩
  have hd' : assouadDim K ≤ u := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hu,hcover⟩
  exact hlu.not_ge (hd ▸ hd' : (m:ℝ) ≤ u)

#print axioms Network.VectorSource.full_patches
end Network.VectorSource
