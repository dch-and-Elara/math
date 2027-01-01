import Article.Realize

namespace ReadOnce
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 850000

variable {x y z w b : ℝ}

theorem both_moves (hx : 1≤x) (hy : 1≤y) (h : (x,y,w) ∈ closure actual)
    (p : 0 < b) (l : b ≤ 1) :
    move b (x,y,w) ∈ closure actual ∧ swap (move b (swap (x,y,w))) ∈ closure actual := by
  have a : x+y ≠ 0 := by linarith
  have c : y+x ≠ 0 := by linarith
  constructor
  · have cont : ContinuousAt vertical (b,x,y,w) := by
      unfold vertical move time
      fun_prop (disch:=simp [p.ne'])
    exact cont.continuousWithinAt.mem_closure (by rw [closure_prod_eq];exact ⟨dense_means p.le l,h⟩)
      vertical_real
  · have cont : ContinuousAt horizontal (1-b,x,y,w) := by
      unfold horizontal swap move time
      fun_prop (disch:=simp [p.ne'])
    have mem := cont.continuousWithinAt.mem_closure
      (by rw [closure_prod_eq];exact ⟨dense_means (sub_nonneg.mpr l) (by linarith),h⟩)
      horizontal_real
    simpa only [horizontal,sub_sub_cancel] using mem

theorem move_value (hx : 1≤x) (hy : 1≤y) (h : y ≤ z) (w : ℝ) :
    let b := (x+y)/(x+z)
    0 < b ∧ b ≤ 1 ∧ move b (x,y,w) = (x,z,w+(time x y-time x z)*G x) := by
  intro b
  have a : 0 < x+y := by linarith
  have c : 0 < x+z := by linarith
  refine ⟨div_pos a c,(div_le_one c).mpr (by linarith),?_⟩
  simp only [move,Prod.mk.injEq,true_and]
  unfold time b
  constructor <;> field_simp; ring

theorem north (hx : 1≤x) (hy : 1≤y) (h : (x,y,w) ∈ closure actual) (hz : y≤z) :
    (x,z,w+(time x y-time x z)*G x) ∈ closure actual := by
  obtain ⟨p,q,e⟩ := move_value hx hy hz w
  exact e ▸ (both_moves hx hy h p q).1

theorem east (hx : 1≤x) (hy : 1≤y) (h : (x,y,w) ∈ closure actual) (hz : x≤z) :
    (z,y,w+(time x y-time z y)*G y) ∈ closure actual := by
  obtain ⟨p,q,e⟩ := move_value hy hx hz w
  have m := (both_moves hx hy h p q).2
  change swap (move _ (y,x,w)) ∈ _ at m
  rw [e] at m
  rw [time_swap x y,time_swap z y]
  exact m

end
end ReadOnce
