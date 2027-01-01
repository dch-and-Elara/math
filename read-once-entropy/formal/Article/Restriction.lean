import Article.Upper

namespace ReadOnce
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {A : Cube} {f : Func A}

theorem remaining (h : Read f) (i j : A.I) :
    inf (restrict f i false) j + inf (restrict f i true) j =
      if i=j then 0 else 2 * inf f j := by
  induction h with
  | zero | zeroBit => simp [fixed_const,constant_inf]
  | leaf =>
    have e : i = j := Subsingleton.elim (α:=Unit) _ _
    rw [ite_eq_left e]
    have a : inf (restrict bitVal i false) j = 0 := constant_inf _ j 0
    have b : inf (restrict bitVal i true) j = 0 := constant_inf _ j 1
    rw [a,b,add_zero]
  | flip _ ih => rw [flip_fix,flip_fix,inf_neg,inf_neg,inf_neg,ih]
  | @both X Y u v a b ia ib =>
    change X.I ⊕ Y.I at i j
    rcases i with i|i <;> rcases j with j|j
    · rw [left_fix,left_fix,inf_left _ b,inf_left _ b,inf_left _ b,←add_mul,ia]
      by_cases e : i=j
      · subst j;erw [ite_eq_left rfl,ite_eq_left rfl,zero_mul]
      erw [ite_eq_right e,ite_eq_right (show (Sum.inl i : X.I ⊕ Y.I) ≠ Sum.inl j from fun h => e (Sum.inl.inj h)),mul_assoc]
    · rw [left_fix,left_fix,inf_right (a.fixed _ _),inf_right (a.fixed _ _),
        inf_right a,←add_mul,(true_means a i).1]
      simp [mul_assoc]
    · rw [right_fix,right_fix,inf_left _ (b.fixed _ _),inf_left _ (b.fixed _ _),
        inf_left _ b,←mul_add,(true_means b i).1]
      simp; ring
    · rw [right_fix,right_fix,inf_right a,inf_right a,inf_right a,←mul_add,ib]
      by_cases e : i=j
      · subst j;erw [ite_eq_left rfl,ite_eq_left rfl,mul_zero]
      erw [ite_eq_right e,ite_eq_right (show (Sum.inr i : X.I ⊕ Y.I) ≠ Sum.inr j from fun h => e (Sum.inr.inj h))]
      ring

theorem total_fix (h : Read f) (i : A.I) :
    (total (restrict f i false) + total (restrict f i true))/2 = total f - inf f i := by
  unfold total
  rw [←sum_add_distrib]
  simp_rw [remaining h]
  have e : (∑ j, if i=j then 0 else 2 * inf f j) =
      ∑ j, (2 * inf f j - if i=j then 2 * inf f i else 0) := by
    apply sum_congr rfl
    intro j _
    by_cases eq : i=j <;> simp [eq]
  rw [e,sum_sub_distrib,←mul_sum]
  simp;ring

def active (f : Func A) := univ.filter (fun i => 0 < inf f i)

theorem fewer (h : Read f) (i : A.I) (t : 0 < inf f i) (b : Bool) :
    (active (restrict f i b)).card < (active f).card := by
  apply card_lt_card
  constructor
  · intro j hj
    have e := remaining h i j
    have p := (mem_filter.mp hj).2
    have u := inf_ge (restrict f i false) j
    have v := inf_ge (restrict f i true) j
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    split at e <;> cases b <;> linarith
  intro inc
  have g := (mem_filter.mp (inc (mem_filter.mpr ⟨mem_univ i,t⟩))).2
  have e := remaining h i i
  rw [ite_eq_left rfl] at e
  have u := inf_ge (restrict f i false) i
  have v := inf_ge (restrict f i true) i
  cases b <;> linarith

theorem zero_of_avg (h : Read f) (e : avg f = 0) : f = fun _ => 0 := by
  have z := (div_eq_zero_iff.mp e).resolve_right A.vol_pos.ne'
  have h0 (x : A.X) : 0 ≤ f x := by rcases h.binary x with a|a <;> simp [a]
  exact funext fun x => (sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp z x (mem_univ x)

theorem inactive (h : Read f) (e : ∀ i, inf f i = 0) :
    (∀ x, f x = 0) ∨ (∀ x, f x = 1) := by
  induction h with
  | zero | zeroBit => exact .inl (fun _ => rfl)
  | leaf => exact (one_ne_zero ((inf_leaf ()).symm.trans (e ()))).elim
  | flip _ ih =>
    have k := ih (fun i => (inf_neg _ i).symm.trans (e i))
    rcases k with k|k
    · exact .inr (fun x => by simp [neg,k])
    · exact .inl (fun x => by simp [neg,k])
  | @both X Y u v a b ia ib =>
    by_cases hu : avg u = 0
    · exact .inl (fun x => by rw [tensor,zero_of_avg a hu,zero_mul])
    by_cases hv : avg v = 0
    · exact .inl (fun x => by rw [tensor,zero_of_avg b hv,mul_zero])
    have p := ia fun i => (mul_eq_zero.mp ((inf_left u b i).symm.trans (e (Sum.inl i)))).resolve_right hv
    have q := ib fun i => (mul_eq_zero.mp ((inf_right a v i).symm.trans (e (Sum.inr i)))).resolve_left hu
    rcases p with p|p <;> rcases q with q|q <;> simp [tensor,p,q]

end
end ReadOnce
