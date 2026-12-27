import GuardGrowth.DetPath
import GuardGrowth.Rename

namespace Width.GuardGrowth.Det

open scoped Classical BigOperators Matrix

variable {A S T : Type*} {r : A → A → Prop} {n m : ℕ} {s t : S}

theorem naming_preserves {E : Edges A S} {z : T} (F : Naming E n s t z)
    (hd : Deterministic E n) : Deterministic F.edges n := by
  rintro i hi x a y y' ⟨u,v,hu,_,he,hx,hy⟩ ⟨u',w,hu',_,he',hx',hy'⟩
  have heq := F.inj i u u' hu hu' (hx.trans hx'.symm)
  subst u'
  exact hy.symm.trans ((congrArg (F.name (i+1)) (hd i hi u a v w he he')).trans hy')

theorem matrix_congr {J : Type*} [Fintype J] [DecidableEq J]
    {f g : ℕ → Matrix J J ℕ} (h : ∀ i < n, f i = g i) :
    matrixWord f n = matrixWord g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matrixWord,matrixWord,h n (by omega),ih (fun i hi => h i (by omega))]

variable [Fintype A] [Fintype S]

/-- Scores are word cardinalities of actual trimmed deterministic codes. -/
def scores (r : A → A → Prop) (s : S) (n : ℕ) : Set ℕ :=
  {k | ∃ E : Edges A S, Trimmed E s s n ∧ Code r E n s s ∧ Deterministic E n ∧
    k = Fintype.card (AcceptedWord E n s s)}

theorem score_of_width [Fintype T] (z : T) {E : Edges A S}
    (C : Code r E n s t) (hr : ∀ a, r a a) (hd : Deterministic E n)
    [Nonempty (AcceptedWord E n s t)]
    (hw : ∀ i ≤ n, Fintype.card (CutState E n s t i) ≤ Fintype.card T) :
    Fintype.card (AcceptedWord E n s t) ∈ scores r z n := by
  obtain ⟨F⟩ := exists_naming z hw
  obtain ⟨⟨w,p,_⟩⟩ := (inferInstance : Nonempty (AcceptedWord E n s t))
  have hs : Productive E n t 0 s := ⟨List.ofFn p.val,by simp,p.property⟩
  exact ⟨F.edges,F.trimmed hs,F.code hs hr C,naming_preserves F hd,(F.card hs).symm⟩

theorem Good.indexed {g h : Snapshot S} {p : GuardPath r g h n} (hp : Good p) :
    ∃ (gs : ℕ → Snapshot S) (es : ℕ → Template A S),
      gs 0 = g ∧ gs n = h ∧ (∀ i < n, Step r (gs i) (gs (i+1)) (es i) ∧ Functional (es i)) ∧
      p.countMatrix = matrixWord (fun i => templateMatrix (es i)) n := by
  induction p with
  | nil => exact ⟨fun _ => g,fun _ => ∅,rfl,rfl,by simp,rfl⟩
  | @snoc h j n p e H ih =>
    obtain ⟨gs,es,hs,ht,hstep,hcount⟩ := ih hp.1
    let gs' (i : ℕ) := if i ≤ n then gs i else j
    let es' (i : ℕ) := if i < n then es i else e
    refine ⟨gs',es',by simp [gs',hs],by simp [gs'],?_,?_⟩
    · intro i hi
      by_cases hh : i < n
      · simpa [gs',es',hh,hh.le,hh] using hstep i hh
      · have he : i = n := by omega
        subst i
        simpa [gs',es',ht] using (show Step r h j e ∧ Functional e from ⟨H,hp.2⟩)
    · rw [GuardPath.countMatrix,hcount,matrixWord,
        matrix_congr (g := fun i => templateMatrix (es' i)) (fun i hi => by simp [es',hi])]
      simp [es']

theorem Good.score {p : GuardPath r (initial s) (initial s) n} (hp : Good p) (hr : ∀ a, r a a) :
    p.countMatrix s s ∈ scores r s n := by
  obtain ⟨gs,es,hs,ht,hstep,hmat⟩ := hp.indexed
  let R : Run r s s n gs es := ⟨hs,ht,fun i hi => (hstep i hi).1⟩
  have C := R.code hr
  refine ⟨templateEdges es,⟨?_,?_⟩,C,fun i hi => (hstep i hi).2,?_⟩
  · intro i hi u hu
    exact R.productive hi ((R.reachable hi u).mp hu)
  · intro i hi u a v he
    exact (R.reachable hi.le u).mpr ((R.step i hi).input he)
  · rw [accepted_card_eq_block C, ← templateWord_block es, ← hmat]

theorem path_of_score (hr : ∀ a, r a a) {k} (hk : k ∈ scores r s n) :
    ∃ p : GuardPath r (initial s) (initial s) n, Good p ∧ k = p.countMatrix s s := by
  obtain ⟨E,ht,C,hd,rfl⟩ := hk
  let g := encodeSnapshot r E s
  let e := encodeTemplate E
  have R := code_encodes_run C hr ht
  have hdet (i : ℕ) (hi : i < n) : Functional (e i) := by
    intro u a v w hv hw
    exact hd i hi u a v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
  have aux (i : ℕ) (hi : i ≤ n) :
      ∃ p : GuardPath r (initial s) (g i) i, Good p ∧
        p.countMatrix = matrixWord (fun j => templateMatrix (e j)) i := by
    induction i with
    | zero =>
      rw [show g 0 = initial s from R.start]
      exact ⟨.nil _,trivial,rfl⟩
    | succ i ih =>
      obtain ⟨p,hp,he⟩ := ih (by omega)
      exact ⟨.snoc p _ (R.step i hi),⟨hp,hdet i hi⟩,by rw [GuardPath.countMatrix,matrixWord,he]⟩
  have hh := aux n le_rfl
  rw [show g n = initial s from R.finish] at hh
  obtain ⟨p,hp,he⟩ := hh
  refine ⟨p,hp,?_⟩
  rw [he,templateWord_block,accepted_card_eq_block C,show templateEdges e = E from encodeTemplate_edges E]

noncomputable def maxCode (r : A → A → Prop) (s : S) (n : ℕ) := sSup (scores r s n)

omit [Fintype S] in
theorem scores_bdd (r : A → A → Prop) (s : S) (n : ℕ) : BddAbove (scores r s n) := by
  refine ⟨Fintype.card (Fin n → A),?_⟩
  rintro _ ⟨E,_,_,_,rfl⟩
  exact Fintype.card_le_of_injective (fun w : AcceptedWord E n s s => w.val) Subtype.val_injective

omit [Fintype S] in
theorem le_maxCode {k : ℕ} (hk : k ∈ scores r s n) : k ≤ maxCode r s n :=
  le_csSup (scores_bdd _ _ _) hk

omit [Fintype A] [Fintype S] in
theorem loop_good (r : A → A → Prop) (s : S) (a : A) (n : ℕ) : Good (loopPath r s a n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,single_good s a⟩

theorem maxCode_mem (s : S) (a : A) (hr : ∀ a, r a a) (n : ℕ) :
    maxCode r s n ∈ scores r s n :=
  Nat.sSup_mem ⟨_,(loop_good r s a n).score hr⟩ (scores_bdd _ _ _)

theorem maxCode_pos (s : S) (a : A) (hr : ∀ a, r a a) (n : ℕ) : 0 < maxCode r s n := by
  obtain ⟨u,hu,hpos⟩ := (loopPath r s a n).reaches s (Finset.mem_singleton_self _)
  have he : u = s := Finset.mem_singleton.mp hu
  subst u
  exact hpos.trans_le (le_maxCode ((loop_good r s a n).score hr))

theorem maxCode_zero (s : S) (a : A) (hr : ∀ a, r a a) : maxCode r s 0 = 1 := by
  obtain ⟨p,_,h⟩ := path_of_score hr (maxCode_mem s a hr 0)
  cases p
  simpa [GuardPath.countMatrix] using h

theorem maxCode_supermul (s : S) (a : A) (hr : ∀ a, r a a) (n m : ℕ) :
    maxCode r s n * maxCode r s m ≤ maxCode r s (n+m) := by
  obtain ⟨p,hp,he⟩ := path_of_score hr (maxCode_mem s a hr n)
  obtain ⟨q,hq,hf⟩ := path_of_score hr (maxCode_mem s a hr m)
  apply le_trans _ (le_maxCode ((hp.append hq).score hr))
  rw [he,hf,GuardPath.count_append,Matrix.mul_apply,mul_comm]
  exact Finset.single_le_sum (f := fun u => q.countMatrix s u * p.countMatrix u s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

#print axioms score_of_width
#print axioms Good.score
#print axioms path_of_score
#print axioms maxCode_supermul

end Width.GuardGrowth.Det