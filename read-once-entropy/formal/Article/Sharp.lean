import Article.Move
import Article.Steps

namespace ReadOnce
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 890000

theorem walk (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    let x := 1+m*r
    ∃ w, (x,x,w) ∈ closure actual ∧ w ≤ diag x ∧ diag x - w ≤ r * (G x-G 1) := by
  induction m with
  | zero =>
    refine ⟨0,?_,?_,?_⟩
    · simpa using (show ((1,1,0):Point) ∈ closure actual from subset_closure initial)
    · simp
    simp
  | succ m ih =>
    let x := 1 + (m:ℝ)*r
    let y := 1 + (↑(m+1:ℕ):ℝ)*r
    have x1 : 1 ≤ x := by unfold x;exact le_add_of_nonneg_right (by positivity)
    have e : y = x + r := by unfold x y;push_cast;ring
    have xy : x ≤ y := e.symm ▸ le_add_of_nonneg_right hr
    obtain ⟨w,h,hw,er⟩ := ih
    change (x,x,w) ∈ _ at h
    change w ≤ diag x at hw
    change diag x-w ≤ r*(G x-G 1) at er
    refine ⟨w + stair x y,?_,?_,?_⟩
    · have a := north (x1.trans xy) x1 (east x1 x1 h xy) xy
      rw [add_assoc] at a
      exact a
    · exact (add_le_add_left hw _).trans (step_upper x1 xy)
    · change diag y-(w+stair x y) ≤ r*(G y-G 1)
      have d := step_error x1 xy
      rw [show y-x=r by linarith] at d
      linarith

theorem diagonal_reachable {x : ℝ} (hx : 1 ≤ x) :
    (x,x,diag x) ∈ closure actual := by
  rw [← closure_closure]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt ((x-1)*(G x-G 1)/ε)
  have hn : 0 < (m:ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (G_mono zero_le_one hx))) he.le) hm
  let r := (x-1)/m
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx) hn.le
  have e : 1+(m:ℝ)*r = x := by rw [show r = (x-1)/m from rfl,mul_div_cancel₀ _ hn.ne',add_sub_cancel]
  have w := walk r hr m
  dsimp only at w
  rw [e] at w
  obtain ⟨a,h,l,h'⟩ := w
  refine ⟨(x,x,a),h,?_⟩
  have err : r*(G x-G 1)<ε := by
    rw [show r = (x-1)/m from rfl,div_mul_eq_mul_div,div_lt_iff₀ hn,mul_comm ε]
    exact (div_lt_iff₀ he).mp hm
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
  exact max_lt he (max_lt he (h'.trans_lt err))

theorem reachable {x y : ℝ} (hx : 1≤x) (hy : 1≤y) : (x,y,V x y) ∈ closure actual := by
  rcases le_total y x with h|h
  · have e := east hy hy (diagonal_reachable hy) h
    rw [show V x y = diag y + (time y y-time x y)*G y by
      rw [V,min_eq_right h,diag,time_diag];ring]
    exact e
  have e := north hx hx (diagonal_reachable hx) h
  rw [show V x y = diag x + (time x x-time x y)*G x by
    rw [V,min_eq_left h,diag,time_diag];ring]
  exact e

#print axioms reachable
end
end ReadOnce
