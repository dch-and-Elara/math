import Article.Barrier

namespace ReadOnce
open Finset
noncomputable section
set_option maxHeartbeats 830000

variable {A B : Cube} {f : Func A} {g : Func B}
def xcoord (f : Func A) (i : A.I) := 2*avg f / inf f i
def ycoord (f : Func A) (i : A.I) := 2*(1-avg f) / inf f i
def charge (f : Func A) (i : A.I) := corrected f i / inf f i
def ratio (f : Func A) (i : A.I) := loss f i / inf f i

abbrev Point := ℝ × ℝ × ℝ
def state (f : Func A) (i : A.I) : Point := (xcoord f i,ycoord f i,charge f i)
def swap (p : Point) : Point := (p.2.1,p.1,p.2.2)
def move (b : ℝ) (p : Point) : Point :=
  (p.1,(p.1+p.2.1)/b-p.1,p.2.2+(1-b)*time p.1 p.2.1*G p.1)
def Valid (p : Point) := 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≤ V p.1 p.2.1

theorem domain (h : Read f) {i} (ht : 0 < inf f i) : 1 ≤ xcoord f i ∧ 1 ≤ ycoord f i :=
  ⟨(one_le_div ht).mpr (admissible h i).1,(one_le_div ht).mpr (admissible h i).2⟩

theorem time_state {i} (ht : 0 < inf f i) : time (xcoord f i) (ycoord f i) = inf f i := by
  rw [time,xcoord,ycoord,←add_div,show 2*avg f+2*(1-avg f)=2 by ring]
  field_simp

theorem terminal_eq {i} (ht : 0 < inf f i) :
    ratio f i = charge f i + terminal (xcoord f i) (ycoord f i) := by
  have he : (xcoord f i-ycoord f i)/2 = -((1-2*avg f)/inf f i) := by
    unfold xcoord ycoord; ring
  rw [ratio,charge,corrected,phi_value ht.ne',terminal,he,G_neg,time_state ht]
  field_simp
  ring

theorem state_neg (f : Func A) (i : A.I) : state (neg f) i = swap (state f i) := by
  unfold state swap charge corrected xcoord ycoord
  simp only [avg_neg,inf_neg,loss_neg,sub_sub_cancel,
    show 1-2*(1-avg f) = -(1-2*avg f) by ring,phi_neg]

theorem spectral_const (A : Cube) (a : ℝ) (ha : a=0 ∨ a=1) :
    spectral (A:=A) (fun _ => a) = 0 := by
  apply sum_eq_zero
  intro s _
  rw [hat_sign]
  by_cases e : s=A.empty
  · subst s
    rw [ite_eq_left rfl,dc,avg_const]
    rcases ha with rfl|rfl <;> norm_num
  rw [ite_eq_right e,hat,←mul_sum,cancel s e]
  simp

theorem spectral_leaf : spectral bitVal = 0 := by
  change (∑ s : Bool, mass (((∑ x : Bool, (1-2*(if x then (1:ℝ) else 0)) *
    (if s && x then -1 else 1)) / (Fintype.card Bool:ℝ))^2)) = 0
  norm_num [Fintype.sum_bool]

theorem state_leaf (i : Cube.bit.I) : state bitVal i = (1,1,0) := by
  have a : spectral (restrict bitVal i false) = 0 := spectral_const Cube.bit 0 (.inl rfl)
  have b : spectral (restrict bitVal i true) = 0 := spectral_const Cube.bit 1 (.inr rfl)
  norm_num [state,xcoord,ycoord,charge,corrected,loss,a,b,spectral_leaf,phi]

theorem Valid.swap' {p : Point} (h : Valid p) : Valid (swap p) :=
  ⟨h.2.1,h.1,h.2.2.trans_eq (V_swap _ _)⟩

theorem axis {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) {b : ℝ} (p : 0 < b) (l : b ≤ 1) :
    y ≤ (x+y)/b-x ∧ time x ((x+y)/b-x) = b*time x y := by
  constructor
  · rw [le_sub_iff_add_le,add_comm,le_div_iff₀ p]
    exact mul_le_of_le_one_right (by linarith) l
  rw [time,add_sub_cancel,time,div_div_eq_mul_div]
  ring

theorem Valid.move' {p : Point} (h : Valid p) {b : ℝ} (hb : 0 < b) (le : b ≤ 1) :
    Valid (move b p) := by
  obtain ⟨hy,eq⟩ := axis h.1 h.2.1 hb le
  refine ⟨h.1,h.2.1.trans hy,?_⟩
  have e := step_bound h.1 h.2.1 hy
  rw [eq] at e
  simp only [move]
  linarith [h.2.2]

end
end ReadOnce
