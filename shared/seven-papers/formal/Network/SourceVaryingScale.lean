import Network.SourceVaryingProfile

namespace Network.Cantor.Varying.Profile
open Filter
open scoped _root_.Topology

variable (P : Profile)

theorem len_tendsto : Tendsto P.len atTop (𝓝 0) :=
  squeeze_zero (fun i => (P.len_pos i).le) P.len_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem len_anti : Antitone P.len := by
  apply antitone_nat_of_succ_le
  intro i
  rw [P.len_succ]
  exact mul_le_of_le_one_right (P.len_pos i).le ((P.sep i).le.trans (by norm_num))

noncomputable def level (R : ℝ) (hR : 0 < R) : ℕ :=
  Nat.find ((P.len_tendsto.eventually (gt_mem_nhds hR)).exists.imp fun _ h => h.le)

theorem level_spec {R : ℝ} (hR : 0 < R) : P.len (P.level R hR) ≤ R := by
  unfold level
  exact Nat.find_spec (p := fun n => P.len n ≤ R) _

theorem lt_level {R : ℝ} (hR : 0 < R) {i : ℕ} (hi : i < P.level R hR) : R < P.len i :=
  lt_of_not_ge (Nat.find_min _ hi)

theorem level_pos {R : ℝ} (hR : 0 < R) (hr : R < 1) : 0 < P.level R hR := by
  by_contra! h
  have he : P.level R hR = 0 := by omega
  have hh := P.level_spec hR
  rw [he,P.len_zero] at hh
  exact hr.not_ge hh

theorem level_comparable {r R : ℝ} (hr : 0 < r) (hP : ∀ i, r ≤ P.ratio i)
    (hR : 0 < R) (hR' : R < 1) : r*R < P.len (P.level R hR) ∧ P.len (P.level R hR) ≤ R := by
  have hn := P.level_pos hR hR'
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hprev := P.lt_level hR (show i < P.level R hR by omega)
  refine ⟨?_,P.level_spec hR⟩
  rw [hi,P.len_succ,mul_comm r]
  exact (mul_lt_mul_of_pos_right hprev hr).trans_le
    (mul_le_mul_of_nonneg_left (hP i) (P.len_pos i).le)

theorem level_ge {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : R < P.len m) : m ≤ P.level R hR := by
  by_contra! h
  exact hm.not_ge ((P.len_anti h.le).trans (P.level_spec hR))

end Profile

theorem ratio_log_dim {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    a * (-Real.log (Cantor.ratio a)) = Real.log 2 := by
  obtain ⟨hr,_,he⟩ := Cantor.ratio_spec ha ha'
  have h := congrArg Real.log he
  rw [Real.log_rpow (by positivity),one_div,Real.log_inv] at h
  exact h

#print axioms Network.Cantor.Varying.Profile.level_comparable
end Network.Cantor.Varying
