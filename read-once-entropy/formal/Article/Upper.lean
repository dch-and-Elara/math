import Article.State

namespace ReadOnce
noncomputable section
set_option maxHeartbeats 900000
variable {A B : Cube} {f : Func A} {g : Func B}

/-- Exact state transition, using the entropy of the 0/1 truth function
first. Correcting the signed DC term gives the path fee. -/
theorem gate (h : Read f) (j : Read g) {i : A.I} {k : B.I} (p : 0 < inf f i)
    {b : ℝ} (hb : 0 < b) (a : avg g = b * avg f) (e : inf g k = b * inf f i)
    (m : rawLoss g k = b * rawLoss f i) : state g k = move b (state f i) := by
  unfold state move
  simp only [Prod.mk.injEq]
  rw [time_state p]
  refine ⟨?_,?_,?_⟩
  · unfold xcoord
    rw [a,e]
    field_simp
  · unfold ycoord xcoord
    rw [a,e]
    field_simp
    ring
  unfold charge
  rw [corrected_eq h,corrected_eq j,a,m,e,show 2*(b*avg f) = b*(2*avg f) by ring,
    phi_scale,phi_value p.ne',xcoord]
  field_simp
  ring

theorem gate_left (h : Read f) (j : Read g) {i : A.I} (p : 0 < inf f i) (hb : 0 < avg g) :
    state (tensor f g) (Sum.inl i) = move (avg g) (state f i) :=
  gate h (h.both j) p hb ((avg_mul _ _).trans (mul_comm _ _))
    ((inf_left _ j _).trans (mul_comm _ _)) (raw_left h j i)

theorem gate_right (h : Read f) (j : Read g) {i : B.I} (p : 0 < inf g i) (hb : 0 < avg f) :
    state (tensor f g) (Sum.inr i) = move (avg f) (state g i) :=
  gate j (h.both j) p hb (avg_mul _ _) (inf_right h _ _) (raw_right h j i)

theorem valid (h : Read f) (i : A.I) (p : 0 < inf f i) : Valid (state f i) := by
  induction h with
  | leaf =>
    rw [state_leaf]
    exact ⟨le_rfl,le_rfl,by change 0 ≤ V 1 1;rw [V_diag,diag_one]⟩
  | zero | zeroBit => rw [constant_inf] at p;exact (lt_irrefl _ p).elim
  | flip _ ih =>
    rw [inf_neg] at p
    rw [state_neg]
    exact (ih i p).swap'
  | @both X Y f g h j ih ij =>
    change X.I ⊕ Y.I at i
    cases i with
    | inl i =>
      rw [inf_left _ j] at p
      have a := pos_of_mul_pos_left p (bounds j.binary).1
      have b := pos_of_mul_pos_right p (inf_ge _ _)
      rw [gate_left h j a b]
      exact (ih i a).move' b (bounds j.binary).2
    | inr i =>
      rw [inf_right h] at p
      have a := pos_of_mul_pos_right p (bounds h.binary).1
      have b := pos_of_mul_pos_left p (inf_ge _ _)
      rw [gate_right h j a b]
      exact (ij i a).move' b (bounds h.binary).2

theorem envelope (h : Read f) (i : A.I) (p : 0 < inf f i) :
    ratio f i ≤ P (xcoord f i) (ycoord f i) := by
  rw [terminal_eq p,P]
  exact add_le_add_left (valid h i p).2.2 _

theorem quantitative (h : Read f) (i : A.I) (p : 0 < inf f i) :
    let x := xcoord f i
    let y := ycoord f i
    0 < inf f i * (G (max x y)-G ((x-y)/2)) ∧
    inf f i * (G (max x y)-G ((x-y)/2)) ≤ cap - ratio f i := by
  obtain ⟨a,b⟩ := domain h p
  have e := deficit a b
  rw [time_state p] at e
  exact ⟨e.1,e.2.trans (sub_le_sub_left (envelope h i p) _)⟩

theorem strict_upper (h : Read f) (i : A.I) (p : 0 < inf f i) : ratio f i < Real.pi^2/2 :=
  sub_pos.mp ((quantitative h i p).1.trans_le (quantitative h i p).2)

#print axioms strict_upper
end
end ReadOnce
