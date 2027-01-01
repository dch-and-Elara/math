import Article.Original

namespace ReadOnce
open Real Set Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def toll (r s t : ℝ) := ∫ u in s..t, fee r/(r+u)^2

theorem toll_exact {r s t : ℝ} (a : 1/2 ≤ r) (b : 1/2 ≤ s) (c : s ≤ t) :
    toll r s t = (1/(r+s)-1/(r+t))*fee r := by
  have h : ContinuousOn (fun u => fee r/(r+u)^2) (Icc s t) :=
    continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun u hu => pow_ne_zero 2 (by linarith [hu.1] : r+u ≠ 0))
  have d (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt (fun z => -fee r/(r+z)) (fee r/(r+u)^2) u := by
    convert (hasDerivAt_const u (-fee r)).div ((hasDerivAt_id' u).const_add r)
      (by linarith [hu.1] : r+u ≠ 0) using 1
    ring
  unfold toll
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le c
    (show ContinuousOn (fun z => -fee r/(r+z)) (Icc s t) from
      fun u hu => (d u hu).continuousAt.continuousWithinAt)
    (fun u hu => d u (Ioo_subset_Icc_self hu)) (h.intervalIntegrable_of_Icc c)]
  ring

inductive Axis : ℝ → ℝ → ℝ → Prop
  | start : Axis (1/2) (1/2) 0
  | vertical {r s t w} (p : Axis r s w) (e : s ≤ t) : Axis r t (w + toll r s t)
  | horizontal {r s t w} (p : Axis r s w) (e : r ≤ t) : Axis t s (w + toll s r t)

theorem Axis.swap {r s w} (p : Axis r s w) : Axis s r w := by
  induction p with
  | start => exact .start
  | vertical _ h ih => exact .horizontal ih h
  | horizontal _ h ih => exact .vertical ih h

theorem time_halves (x y : ℝ) : 1/(x/2+y/2) = time x y := by
  rw [←add_div,time,div_div_eq_mul_div,one_mul]

theorem Axis.next {p : Point} (h : Axis (p.1/2) (p.2.1/2) p.2.2)
    (a : 1 ≤ p.1) (d : 1 ≤ p.2.1) {b} (u : 0<b) (v : b≤1) :
    Axis ((move b p).1/2) ((move b p).2.1/2) (move b p).2.2 := by
  obtain ⟨hy,e⟩ := axis a d u v
  have l : p.2.1/2 ≤ ((p.1+p.2.1)/b-p.1)/2 := by linarith
  have g := h.vertical l
  rw [toll_exact (by linarith) (by linarith) l,time_halves,time_halves,e,fee,
    show 2*(p.1/2) = p.1 by ring,←sub_mul_one_aux] at g
  exact g
where
  sub_mul_one_aux (t b : ℝ) : (1-b)*t = t-b*t := by ring

theorem actual_path {A : Cube} {f : Func A} (h : Read f) (i : A.I) (p : 0 < inf f i) :
    Axis ((state f i).1/2) ((state f i).2.1/2) (state f i).2.2 := by
  induction h with
  | leaf => rw [state_leaf]; exact .start
  | zero | zeroBit => rw [constant_inf] at p;exact (lt_irrefl _ p).elim
  | flip _ ih =>
    rw [inf_neg] at p
    rw [state_neg]
    exact (ih i p).swap
  | @both X Y f g h j ih ij =>
    change X.I ⊕ Y.I at i
    cases i with
    | inl i =>
      rw [inf_left _ j] at p
      have a := pos_of_mul_pos_left p (bounds j.binary).1
      have b := pos_of_mul_pos_right p (inf_ge _ _)
      rw [gate_left h j a b]
      exact Axis.next (p:=state f i) (ih i a) (domain h a).1 (domain h a).2 b (bounds j.binary).2
    | inr i =>
      rw [inf_right h] at p
      have a := pos_of_mul_pos_right p (bounds h.binary).1
      have b := pos_of_mul_pos_left p (inf_ge _ _)
      rw [gate_right h j a b]
      exact Axis.next (p:=state g i) (ij i a) (domain j a).1 (domain j a).2 b (bounds h.binary).2

theorem loss_as_path {A : Cube} {f : Func A} (h : Read f) (i : A.I) (p : 0 < inf f i) :
    let r := avg f/inf f i
    let s := (1-avg f)/inf f i
    ∃ w, Axis r s w ∧ loss f i / inf f i = w + G |r-s|/(r+s) := by
  intro r s
  have a : xcoord f i = 2*r := by unfold xcoord r; ring
  have b : ycoord f i = 2*s := by unfold ycoord s; ring
  refine ⟨charge f i,?_,?_⟩
  · have t := actual_path h i p
    simp only [state,a,b,show 2*r/2=r by ring,show 2*s/2=s by ring] at t
    exact t
  change ratio f i = _
  rw [terminal_eq p,terminal,a,b,G_abs,show (2*r-2*s)/2=r-s by ring,time,←mul_add]
  have z : 0 < r+s := by
    have e := domain h p
    rw [a,b] at e
    linarith [e.1,e.2]
  field_simp

theorem Axis.control {r s w} (p : Axis r s w) :
    1/2 ≤ r ∧ 1/2 ≤ s ∧ w ≤ V (2*r) (2*s) := by
  have step {x y z t : ℝ} (h : 1/2 ≤ x ∧ 1/2 ≤ y ∧ t ≤ V (2*x) (2*y)) (a : y ≤ z) :
      1/2 ≤ x ∧ 1/2 ≤ z ∧ t+toll x y z ≤ V (2*x) (2*z) := by
    refine ⟨h.1,h.2.1.trans a,?_⟩
    have u (l : ℝ) : time (2*x) (2*l) = 1/(x+l) := by
      rw [←time_halves,show 2*x/2=x by ring,show 2*l/2=l by ring]
    have d := step_bound (x:=2*x) (y:=2*y) (z:=2*z) (by linarith [h.1])
      (by linarith [h.2.1]) (by linarith)
    rw [u,u] at d
    rw [toll_exact h.1 h.2.1 a,fee]
    exact (add_le_add_left h.2.2 _).trans d
  induction p with
  | start => norm_num [V_diag]
  | vertical _ h ih => exact step ih h
  | horizontal _ h ih =>
    have t := step ⟨ih.2.1,ih.1,ih.2.2.trans_eq (V_swap _ _)⟩ h
    exact ⟨t.2.1,t.1,t.2.2.trans_eq (V_swap _ _)⟩

#print axioms toll_exact
#print axioms loss_as_path
#print axioms Axis.control
end
end ReadOnce
