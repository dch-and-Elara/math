import Article.Barrier

/-! One two-segment stair has a nonnegative error at most the mesh
times the increase of G. These increments telescope exactly. -/
namespace ReadOnce
open Set
noncomputable section
set_option maxHeartbeats 790000
variable {a b : ℝ}

theorem upper_increment (ha : 1 ≤ a) (h : a ≤ b) :
    diag b - diag a ≤ (1/a - 1/b)*G b := by
  let f := fun x => diag x + G b/x
  have xp (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := zero_lt_one.trans_le (ha.trans hx.1)
  have m : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun x => (G x-G b)/x^2)
      (convex_Icc _ _) ?_ ?_ ?_
    · exact (cont_diag.mono (show Icc a b ⊆ Ici (1:ℝ) from fun _ hx => ha.trans hx.1)).add
        (continuousOn_const.div continuousOn_id (fun x hx => (xp x hx).ne'))
    · rw [interior_Icc]
      intro x hx
      have e := deriv_diag (ha.trans_lt hx.1)
      have l := (hasDerivAt_const x (G b)).div (hasDerivAt_id' x) (xp x (Ioo_subset_Icc_self hx)).ne'
      apply HasDerivAt.hasDerivWithinAt
      convert e.add l using 1
      ring
    rw [interior_Icc]
    intro x hx
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (G_mono (xp _ (Ioo_subset_Icc_self hx)).le hx.2.le)) (sq_nonneg _)
  have e := m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold f at e
  rw [div_eq_mul_one_div,div_eq_mul_one_div (G b) a] at e
  linarith

def stair (a b : ℝ) :=
  (time a a - time b a)*G a + (time b a - time b b)*G b

theorem step_upper (ha : 1 ≤ a) (h : a ≤ b) : diag a + stair a b ≤ diag b := by
  have x := step_bound ha ha h
  have y := step_bound (ha.trans h) ha h
  rw [V_diag,V_swap a b,time_swap a b] at x
  rw [V_diag] at y
  unfold stair
  linarith

theorem step_error (ha : 1 ≤ a) (h : a ≤ b) :
    diag b - diag a - stair a b ≤ (b-a)*(G b-G a) := by
  have a0 := zero_lt_one.trans_le ha
  have b0 := a0.trans_le h
  have gp := G_mono a0.le h
  have num : 1/a - time b a ≤ b-a := by
    calc
      _ = (b-a)/(a*(b+a)) := by unfold time;field_simp;ring
      _ ≤ _ := div_le_self (sub_nonneg.mpr h) (one_le_mul_of_one_le_of_one_le ha (by linarith))
  have e := mul_le_mul_of_nonneg_right num (sub_nonneg.mpr gp)
  have x := upper_increment ha h
  rw [stair,time_diag,time_diag]
  linarith

end
end ReadOnce
