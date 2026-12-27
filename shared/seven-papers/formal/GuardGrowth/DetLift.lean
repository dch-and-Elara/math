import GuardGrowth.DetCodes

namespace Width.GuardGrowth.Det

open scoped Classical Matrix BigOperators

variable {A S : Type*} {r : A → A → Prop} {s : S} {g h : Snapshot S} {n : ℕ}

/-- The finite deterministic alphabet is trimmed in its own guard graph. -/
abbrev Letter (r : A → A → Prop) (s : S) :=
  {x : Node r s × Node r s × Template A S //
    Step r x.1.val x.2.1.val x.2.2 ∧ Functional x.2.2}

def loop (r : A → A → Prop) (s : S) (a : A) : Letter r s :=
  ⟨(base r s,base r s,{(s,a,s)}),single_step r s a,single_good s a⟩

def Letter.src (e : Letter r s) := e.val.1
def Letter.dst (e : Letter r s) := e.val.2.1
def Letter.moves (e : Letter r s) := e.val.2.2

variable [Fintype A] [Fintype S]

noncomputable instance (r : A → A → Prop) (s : S) : Fintype (Letter r s) := Fintype.ofFinite _

noncomputable def Letter.lift (e : Letter r s) : Matrix (Node r s × S) (Node r s × S) ℕ :=
  matrixLift e.src e.dst (templateMatrix e.moves)

theorem path_of_product (e : ℕ → Letter r s) (n : ℕ)
    (hne : matrixWord (fun i => (e i).lift) (n+1) ≠ 0) :
    ∃ p : GuardPath r (e 0).src.val (e n).dst.val (n+1), Good p ∧
      matrixWord (fun i => (e i).lift) (n+1) = matrixLift (e 0).src (e n).dst p.countMatrix := by
  induction n with
  | zero =>
    exact ⟨.snoc (.nil _) (e 0).moves (e 0).property.1,⟨trivial,(e 0).property.2⟩,
      by simp [matrixWord,Letter.lift,GuardPath.countMatrix]⟩
  | succ n ih =>
    have hprev : matrixWord (fun i => (e i).lift) (n+1) ≠ 0 := by
      intro hz
      exact hne (by rw [matrixWord,hz,mul_zero])
    obtain ⟨p,hp,he⟩ := ih hprev
    have hmatch : (e n).dst = (e (n+1)).src := by
      by_contra h
      apply hne
      rw [matrixWord,he,Letter.lift,matrixLift_mul_ne _ _ _ _ h]
    have H : Step r (e n).dst.val (e (n+1)).dst.val (e (n+1)).moves :=
      hmatch ▸ (e (n+1)).property.1
    refine ⟨p.snoc _ H,⟨hp,(e (n+1)).property.2⟩,?_⟩
    rw [matrixWord,he,Letter.lift,← hmatch,matrixLift_mul]
    rfl

theorem Good.product {p : GuardPath r g h n} (hp : Good p)
    (hg : Live r s g) (hh : Live r s h) (hn : 0 < n) :
    ∃ e : ℕ → Letter r s, matrixWord (fun i => (e i).lift) n =
      matrixLift (⟨g,hg⟩ : Node r s) ⟨h,hh⟩ p.countMatrix := by
  induction p with
  | nil => omega
  | @snoc h j n p e H ih =>
    have hmid : Live r s h := ⟨hg.1.trans ⟨n,p,hp.1⟩,
      (show Can r h j from ⟨1,.snoc (.nil _) e H,trivial,hp.2⟩).trans hh.2⟩
    let last : Letter r s := ⟨(⟨h,hmid⟩,⟨j,hh⟩,e),H,hp.2⟩
    by_cases hn0 : n = 0
    · subst n
      cases p
      exact ⟨fun _ => last,by simp [matrixWord,GuardPath.countMatrix,Letter.lift,last,
        Letter.src,Letter.dst,Letter.moves]⟩
    obtain ⟨f,hf⟩ := ih hp.1 hmid (Nat.pos_of_ne_zero hn0)
    let f' (i : ℕ) := if i < n then f i else last
    refine ⟨f',?_⟩
    rw [matrixWord,matrix_congr (g := fun i => (f i).lift)
      (fun i hi => by simp [f',hi]),hf]
    have hl : (f' n).lift = matrixLift (⟨h,hmid⟩ : Node r s) ⟨j,hh⟩ (templateMatrix e) := by
      simp [f',last,Letter.lift,Letter.src,Letter.dst,Letter.moves]
    rw [hl,matrixLift_mul]
    rfl

noncomputable def extend (a : A) (f : Fin n → Letter r s) (i : ℕ) :=
  if hi : i < n then f ⟨i,hi⟩ else loop r s a

/-- Maximum of the entry sum over all length-n words in the finite family. -/
noncomputable def maxProduct (r : A → A → Prop) (s : S) (a : A) (n : ℕ) : ℕ :=
  Finset.univ.sup (fun f : Fin n → Letter r s =>
    entrySum (matrixWord (fun i => (extend a f i).lift) n))

theorem le_maxProduct (a : A) (n : ℕ) (f : ℕ → Letter r s) :
    entrySum (matrixWord (fun i => (f i).lift) n) ≤ maxProduct r s a n := by
  let fn : Fin n → Letter r s := fun i => f i.val
  have he : matrixWord (fun i => (extend a fn i).lift) n =
      matrixWord (fun i => (f i).lift) n := matrix_congr (fun i hi => by simp [extend,fn,hi])
  rw [← he]
  exact Finset.le_sup (f := fun f : Fin n → Letter r s =>
    entrySum (matrixWord (fun i => (extend a f i).lift) n)) (Finset.mem_univ fn)

theorem exists_maxProduct (r : A → A → Prop) (s : S) (a : A) (n : ℕ) :
    ∃ f : ℕ → Letter r s, maxProduct r s a n = entrySum (matrixWord (fun i => (f i).lift) n) := by
  have h : (Finset.univ : Finset (Fin n → Letter r s)).Nonempty :=
    ⟨fun _ => loop r s a, Finset.mem_univ _⟩
  obtain ⟨f,_,he⟩ := Finset.exists_mem_eq_sup _ h (fun f =>
    entrySum (matrixWord (fun i => (extend a f i).lift) n))
  exact ⟨extend a f,he⟩

theorem maxProduct_submul (r : A → A → Prop) (s : S) (a : A) (n m : ℕ) :
    maxProduct r s a (n+m) ≤ maxProduct r s a n * maxProduct r s a m := by
  obtain ⟨f,hf⟩ := exists_maxProduct r s a (n+m)
  rw [hf,matrixWord_add]
  exact (entrySum_mul_le _ _).trans (by
    rw [mul_comm]
    exact Nat.mul_le_mul (le_maxProduct a n f) (le_maxProduct a m (fun j => f (n+j))))

theorem code_le_product (s : S) (a : A) (hr : ∀ a, r a a) (n : ℕ) :
    maxCode r s n ≤ maxProduct r s a n := by
  by_cases hn : n = 0
  · subst n
    rw [maxCode_zero s a hr]
    have he := le_maxProduct a 0 (fun _ => loop r s a)
    rw [matrixWord] at he
    apply le_trans _ he
    let z := (base r s,s)
    let P : Matrix (Node r s × S) (Node r s × S) ℕ := 1
    have h : P z z = 1 := by simp [P]
    exact h.ge.trans ((Finset.single_le_sum (f := P z)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, P i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)))
  obtain ⟨p,hp,hk⟩ := path_of_score hr (maxCode_mem s a hr n)
  obtain ⟨f,hf⟩ := hp.product (base r s).property (base r s).property (Nat.pos_of_ne_zero hn)
  have h := le_maxProduct a n f
  rw [hf,entrySum_lift,GuardPath.closed_entry r s _ (Nat.pos_of_ne_zero hn)] at h
  exact hk.le.trans h

/-- Every positive-length nonzero product is a single deterministic block.
This bound is independent of the confusability relation. -/
theorem maxProduct_le (r : A → A → Prop) (s : S) (a : A) (hn : 0 < n) :
    maxProduct r s a n ≤ Fintype.card S * Fintype.card A ^ n := by
  obtain ⟨f,hf⟩ := exists_maxProduct r s a n
  cases n with
  | zero => omega
  | succ n =>
    by_cases hz : matrixWord (fun i => (f i).lift) (n+1) = 0
    · simp [hf,hz,entrySum]
    obtain ⟨p,hp,he⟩ := path_of_product f n hz
    rw [hf,he,entrySum_lift]
    exact sum_le hp

theorem padding (s : S) (a : A) (hr : ∀ a, r a a) (hn : 0 < n) :
    ∃ k ≤ 2 * Fintype.card (Node r s), maxProduct r s a n ≤ maxCode r s (n+k) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨f,hf⟩ := exists_maxProduct r s a (n+1)
    have hne : matrixWord (fun i => (f i).lift) (n+1) ≠ 0 := by
      intro hz
      have hpos := (maxCode_pos s a hr (n+1)).trans_le (code_le_product s a hr (n+1))
      simp [hf,hz,entrySum] at hpos
    obtain ⟨p,hp,he⟩ := path_of_product f n hne
    obtain ⟨i,hi,q,hq⟩ := short_connection (base r s) (f 0).src (f 0).src.property.1
    obtain ⟨j,hj,w,hw⟩ := short_connection (f n).dst (base r s) (f n).dst.property.2
    have hle := p.padding_ge (Nat.succ_pos n) q w
    have hclosed := ((hq.append hp).append hw).score hr
    refine ⟨i+j,by omega,?_⟩
    rw [hf,he,entrySum_lift,show n+1+(i+j) = i+(n+1)+j by omega]
    rw [GuardPath.closed_entry r s _ (by omega)] at hle
    exact hle.trans (le_maxCode hclosed)

#print axioms path_of_product
#print axioms Good.product
#print axioms code_le_product
#print axioms maxProduct_le
#print axioms padding

end Width.GuardGrowth.Det