import GuardGrowth.Finite

namespace Width.GuardGrowth

open scoped Matrix BigOperators Classical

variable {A S : Type*} [Fintype A] [Fintype S] (r : A → A → Prop) (s : S)

private theorem entry_le_sum {J : Type*} [Fintype J] (P : Matrix J J ℕ) (v u : J) :
    P v u ≤ entrySum P :=
  (Finset.single_le_sum (f := P v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans
    (Finset.single_le_sum (f := fun j => ∑ i, P j i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

theorem GuardPath.closed_entry {n : ℕ} (p : GuardPath r (initial s) (initial s) n) (hn : 0 < n) :
    entrySum p.countMatrix = p.countMatrix s s := by
  have hrow (v : S) : (∑ u, p.countMatrix v u) = p.countMatrix v s := by
    rw [Finset.sum_eq_single s]
    · intro u _ hne
      by_contra hz
      exact hne (Finset.mem_singleton.mp (p.source_mem hn (Nat.pos_of_ne_zero hz)))
    · simp
  unfold entrySum
  simp_rw [hrow]
  rw [Finset.sum_eq_single s]
  · intro v _ hne
    by_contra hz
    exact hne (Finset.mem_singleton.mp (p.target_mem hn (Nat.pos_of_ne_zero hz)))
  · simp

noncomputable def extendWord (a : A) {n : ℕ} (f : Fin n → GuardLetter r s) (i : ℕ) :
    GuardLetter r s := if hi : i < n then f ⟨i,hi⟩ else loopLetter r s a

/-- Maximum entry sum over the finite set of lifted words of length `n`. -/
noncomputable def productMax (a : A) (n : ℕ) : ℕ :=
  Finset.univ.sup (fun f : Fin n → GuardLetter r s =>
    entrySum (matrixWord (fun i => (extendWord r s a f i).lifted) n))

private theorem word_congr {J : Type*} [Fintype J] [DecidableEq J]
    {f g : ℕ → Matrix J J ℕ} {n} (h : ∀ i < n, f i = g i) :
    matrixWord f n = matrixWord g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matrixWord,matrixWord,h n (by omega),ih (fun i hi => h i (by omega))]

theorem le_productMax (a : A) (n : ℕ) (f : ℕ → GuardLetter r s) :
    entrySum (matrixWord (fun i => (f i).lifted) n) ≤ productMax r s a n := by
  let fn : Fin n → GuardLetter r s := fun i => f i.val
  have he : matrixWord (fun i => (extendWord r s a fn i).lifted) n =
      matrixWord (fun i => (f i).lifted) n := word_congr (fun i hi => by simp [extendWord,fn,hi])
  rw [← he]
  exact Finset.le_sup (f := fun f : Fin n → GuardLetter r s =>
    entrySum (matrixWord (fun i => (extendWord r s a f i).lifted) n)) (Finset.mem_univ fn)

theorem exists_productMax (a : A) (n : ℕ) :
    ∃ f : ℕ → GuardLetter r s,
      productMax r s a n = entrySum (matrixWord (fun i => (f i).lifted) n) := by
  have h : (Finset.univ : Finset (Fin n → GuardLetter r s)).Nonempty :=
    ⟨fun _ => loopLetter r s a, Finset.mem_univ _⟩
  obtain ⟨f,_,he⟩ := Finset.exists_mem_eq_sup _ h (fun f =>
    entrySum (matrixWord (fun i => (extendWord r s a f i).lifted) n))
  exact ⟨extendWord r s a f, he⟩

theorem productMax_submul (a : A) (n m : ℕ) :
    productMax r s a (n+m) ≤ productMax r s a n * productMax r s a m := by
  obtain ⟨f,hf⟩ := exists_productMax r s a (n+m)
  rw [hf,matrixWord_add]
  exact (entrySum_mul_le _ _).trans (by
    rw [mul_comm]
    exact Nat.mul_le_mul (le_productMax r s a n f) (le_productMax r s a m (fun j => f (n+j))))

def loopPath (a : A) : (n : ℕ) → GuardPath r (initial s) (initial s) n
  | 0 => .nil _
  | n+1 => .snoc (loopPath a n) {(s,a,s)} (single_step r s a)

theorem productMax_pos (a : A) (n : ℕ) : 0 < productMax r s a n := by
  by_cases hn : n = 0
  · subst n
    have he := le_productMax r s a 0 (fun _ => loopLetter r s a)
    rw [matrixWord] at he
    exact (show (0 : ℕ) < (1 : Matrix (GuardNode r s × S) (GuardNode r s × S) ℕ)
      (baseNode r s,s) (baseNode r s,s) by simp)
      |>.trans_le ((entry_le_sum _ _ _).trans he)
  · let p := loopPath r s a n
    obtain ⟨u,hu,hpos⟩ := p.reaches s (Finset.mem_singleton_self _)
    obtain ⟨e,he⟩ := p.exists_product (baseNode r s).property (baseNode r s).property (by omega)
    have hf := le_productMax r s a n e
    rw [he, entrySum_lift] at hf
    exact hpos.trans_le ((entry_le_sum _ _ _).trans hf)

def codeScores (n : ℕ) : Set ℕ :=
  {k | ∃ E : Edges A S, Trimmed E s s n ∧ Code r E n s s ∧ k = Fintype.card (AcceptedWord E n s s)}

noncomputable def codeMax (n : ℕ) : ℕ := sSup (codeScores r s n)

theorem codeScore_le_productMax (a : A) (n : ℕ) {k : ℕ} (hk : k ∈ codeScores r s n)
    (hr : ∀ a, r a a) : k ≤ productMax r s a n := by
  obtain ⟨E,ht,hC,rfl⟩ := hk
  by_cases hn : n = 0
  · subst n
    simpa [accepted_card_eq_block hC, block_zero] using Nat.succ_le_of_lt (productMax_pos r s a 0)
  obtain ⟨p,hp⟩ := (code_encodes_run hC hr ht).path_count
  rw [templateWord_block, encodeTemplate_edges] at hp
  obtain ⟨f,hf⟩ := p.exists_product (baseNode r s).property (baseNode r s).property (by omega)
  rw [accepted_card_eq_block hC, ← hp]
  apply (entry_le_sum _ _ _).trans
  have hh := le_productMax r s a n f
  rwa [hf,entrySum_lift] at hh

theorem le_codeMax (a : A) (n : ℕ) (hr : ∀ a, r a a) {k : ℕ} (hk : k ∈ codeScores r s n) :
    k ≤ codeMax r s n :=
  le_csSup ⟨_,fun _ h => codeScore_le_productMax r s a n h hr⟩ hk

private theorem codeScores_zero (hr : ∀ a, r a a) :
    1 ∈ codeScores r s 0 := by
  let E : Edges A S := fun _ _ _ _ => False
  have ht : Trimmed E s s 0 := by
    refine ⟨?_,fun i hi => by omega⟩
    intro i hi u hu
    have he : i = 0 := by omega
    subst i
    obtain ⟨p,hp,hP⟩ := hu
    rw [List.length_eq_zero_iff] at hp
    subst p
    exact ⟨[],rfl,hP.symm⟩
  have hC : Code r E 0 s s := by
    apply code_of_no_final_conflict hr
    rintro ⟨p,q,hp,hq,_,_,hne,_⟩
    simp only [List.length_eq_zero_iff] at hp hq
    exact hne (hp.trans hq.symm)
  exact ⟨E,ht,hC,by simp [accepted_card_eq_block hC,block_zero]⟩

theorem codeScores_nonempty (a : A) (n : ℕ) (hr : ∀ a, r a a) : (codeScores r s n).Nonempty := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1,codeScores_zero r s hr⟩
  · let p := loopPath r s a n
    obtain ⟨E,hC,ht,he⟩ := p.closed_count (by omega) hr
    exact ⟨_,E,ht,hC,he⟩

theorem codeMax_mem (a : A) (n : ℕ) (hr : ∀ a, r a a) : codeMax r s n ∈ codeScores r s n :=
  Nat.sSup_mem (codeScores_nonempty r s a n hr) ⟨_,fun _ h => codeScore_le_productMax r s a n h hr⟩

theorem codeMax_le_productMax (a : A) (n : ℕ) (hr : ∀ a, r a a) :
    codeMax r s n ≤ productMax r s a n :=
  csSup_le (codeScores_nonempty r s a n hr) (fun _ h => codeScore_le_productMax r s a n h hr)

theorem codeMax_pos (a : A) (n : ℕ) (hr : ∀ a, r a a) : 0 < codeMax r s n := by
  by_cases hn : n = 0
  · subst n
    exact (by decide : 0 < 1).trans_le (le_codeMax r s a 0 hr (codeScores_zero r s hr))
  · let p := loopPath r s a n
    obtain ⟨u,_,hu⟩ := p.reaches s (Finset.mem_singleton_self _)
    obtain ⟨E,hC,ht,he⟩ := p.closed_count (by omega) hr
    exact hu.trans_le ((entry_le_sum _ _ _).trans (le_codeMax r s a n hr ⟨E,ht,hC,he⟩))

theorem codeMax_zero (a : A) (hr : ∀ a, r a a) : codeMax r s 0 = 1 := by
  obtain ⟨E,_,hC,h⟩ := codeMax_mem r s a 0 hr
  simpa [accepted_card_eq_block hC,block_zero] using h

theorem codeMax_supermul (a : A) (n m : ℕ) (hr : ∀ a, r a a) :
    codeMax r s n * codeMax r s m ≤ codeMax r s (n+m) := by
  by_cases hn : n = 0
  · simp [hn, codeMax_zero r s a hr]
  by_cases hm : m = 0
  · simp [hm, codeMax_zero r s a hr]
  obtain ⟨E,htE,CE,hE⟩ := codeMax_mem r s a n hr
  obtain ⟨F,htF,CF,hF⟩ := codeMax_mem r s a m hr
  obtain ⟨p,hp⟩ := (code_encodes_run CE hr htE).path_count
  obtain ⟨q,hq⟩ := (code_encodes_run CF hr htF).path_count
  rw [templateWord_block, encodeTemplate_edges] at hp hq
  let w := p.append q
  obtain ⟨T,CT,htT,hT⟩ := w.closed_count (by omega) hr
  apply (show _ ≤ entrySum w.countMatrix from ?_).trans
    (le_codeMax r s a (n+m) hr ⟨T,htT,CT,hT⟩)
  rw [hE,hF,accepted_card_eq_block CE,accepted_card_eq_block CF,← hp,← hq,GuardPath.count_append]
  apply le_trans _ (entry_le_sum _ s s)
  rw [Matrix.mul_apply, mul_comm]
  exact Finset.single_le_sum (f := fun u => q.countMatrix s u * p.countMatrix u s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- Any maximizing nonzero lifted word can be padded to a closed guard path
using at most two times the number of live guards. -/
theorem productMax_padding (a : A) (hr : ∀ a, r a a) {n : ℕ} (hn : 0 < n) :
    ∃ k ≤ 2 * Fintype.card (GuardNode r s), productMax r s a n ≤ codeMax r s (n+k) := by
  obtain ⟨f,hf⟩ := exists_productMax r s a n
  have hne : matrixWord (fun i => (f i).lifted) n ≠ 0 := by
    intro he
    have hp := productMax_pos r s a n
    simp [hf, he, entrySum] at hp
  obtain ⟨m,hm⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  subst n
  obtain ⟨p,hp⟩ := exists_path_of_product f m hne
  let g := (f 0).source
  let h := (f m).target
  obtain ⟨a₁,ha₁,⟨enter⟩⟩ := GuardPath.short_connection (baseNode r s) g g.property.1
  obtain ⟨a₂,ha₂,⟨leave⟩⟩ := GuardPath.short_connection h (baseNode r s) h.property.2
  let q := (enter.append p).append leave
  obtain ⟨E,hC,ht,he⟩ := q.closed_count (by omega) hr
  refine ⟨a₁+a₂,by omega,?_⟩
  rw [hf,hp,entrySum_lift]
  have hle := p.padding_ge (Nat.succ_pos _) enter leave
  rw [show (m+1)+(a₁+a₂) = a₁+(m+1)+a₂ by omega]
  exact hle.trans (le_codeMax r s a _ hr ⟨E,ht,hC,he⟩)

#print axioms codeMax_supermul
#print axioms productMax_submul
#print axioms productMax_padding

end Width.GuardGrowth
