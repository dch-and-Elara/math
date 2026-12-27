import GuardGrowth.Matrices

namespace Width.GuardGrowth

open scoped Matrix BigOperators Classical

variable {A S : Type*}

/-- A directed path retaining every transition template and its certification. -/
inductive GuardPath (r : A → A → Prop) : Snapshot S → Snapshot S → ℕ → Type _ where
  | nil (g) : GuardPath r g g 0
  | snoc {g h j n} (p : GuardPath r g h n) (e : Template A S) (H : Step r h j e) :
      GuardPath r g j (n+1)

namespace GuardPath

variable {r : A → A → Prop} {g h j : Snapshot S} {n m : ℕ}

def append (p : GuardPath r g h n) :
    {j : Snapshot S} → {m : ℕ} → GuardPath r h j m → GuardPath r g j (n+m)
  | _, _, .nil _ => p
  | _, _, .snoc rest e H => .snoc (append p rest) e H

variable [Fintype A] [Fintype S]

noncomputable def countMatrix : {h : Snapshot S} → {n : ℕ} → GuardPath r g h n → Matrix S S ℕ
  | _, _, .nil _ => 1
  | _, _, .snoc p e _ => templateMatrix e * countMatrix p

theorem count_append (p : GuardPath r g h n) (q : GuardPath r h j m) :
    (p.append q).countMatrix = q.countMatrix * p.countMatrix := by
  induction q with
  | nil => simp [append,countMatrix]
  | snoc p' e H ih =>
    rw [append,countMatrix,countMatrix,ih,mul_assoc]

private theorem product_entry_pos {P Q : Matrix S S ℕ} {v u j : S}
    (hP : 0 < P v j) (hQ : 0 < Q j u) : 0 < (P*Q) v u := by
  rw [Matrix.mul_apply]
  exact (Nat.mul_pos hP hQ).trans_le (Finset.single_le_sum
    (f := fun k => P v k * Q k u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem reaches (p : GuardPath r g h n) (v : S) (hv : v ∈ h.1) :
    ∃ u ∈ g.1, 0 < p.countMatrix v u := by
  induction p generalizing v with
  | nil => exact ⟨v,hv,by simp [countMatrix]⟩
  | snoc p e H ih =>
    obtain ⟨j,a,he⟩ := (H.targets v).mp hv
    obtain ⟨u,hu,hP⟩ := ih j (H.input he)
    exact ⟨u,hu,product_entry_pos (templateMatrix_positive.mpr ⟨a,he⟩) hP⟩

theorem completes (p : GuardPath r g h n) (u : S) (hu : u ∈ g.1) :
    ∃ v ∈ h.1, 0 < p.countMatrix v u := by
  induction p with
  | nil => exact ⟨u,hu,by simp [countMatrix]⟩
  | snoc p e H ih =>
    obtain ⟨j,hj,hP⟩ := ih
    obtain ⟨a,v,he⟩ := H.nondead j hj
    exact ⟨v,H.target_mem he,product_entry_pos (templateMatrix_positive.mpr ⟨a,he⟩) hP⟩

theorem source_mem (p : GuardPath r g h n) (hn : 0 < n) {u v : S}
    (hp : 0 < p.countMatrix v u) : u ∈ g.1 := by
  induction p generalizing u v with
  | nil => omega
  | @snoc h j n p e H ih =>
    change 0 < (templateMatrix e * p.countMatrix) v u at hp
    rw [Matrix.mul_apply] at hp
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hp)
    have he := mul_ne_zero_iff.mp hz
    by_cases hn : n = 0
    · subst n
      cases p
      have huv : z = u := by
        by_contra hne
        exact he.2 (by simp [countMatrix, hne])
      subst z
      obtain ⟨a,ha⟩ := templateMatrix_positive.mp (Nat.pos_of_ne_zero he.1)
      exact H.input ha
    · exact ih (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero he.2)

theorem target_mem (p : GuardPath r g h n) (hn : 0 < n) {u v : S}
    (hp : 0 < p.countMatrix v u) : v ∈ h.1 := by
  cases p with
  | nil => omega
  | snoc p e H =>
    change 0 < (templateMatrix e * p.countMatrix) v u at hp
    rw [Matrix.mul_apply] at hp
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hp)
    obtain ⟨a,ha⟩ := templateMatrix_positive.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hz).1)
    exact H.target_mem ha

/-- Entry and exit paths give at least one completion for each positive
entry in the interior product. -/
theorem padding_ge {s t : S} {a b : ℕ} (p : GuardPath r g h n) (hn : 0 < n)
    (enter : GuardPath r (initial s) g a) (leave : GuardPath r h (initial t) b) :
    entrySum p.countMatrix ≤ entrySum ((enter.append p).append leave).countMatrix := by
  have henter : entrySum p.countMatrix ≤ entrySum (p.countMatrix * enter.countMatrix) := by
    apply entrySum_mul_right_lower
    intro v u hp
    obtain ⟨x,_,hx⟩ := enter.reaches u (p.source_mem hn hp)
    exact hx.trans_le (Finset.single_le_sum (f := fun k => enter.countMatrix u k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  rw [count_append, count_append]
  apply henter.trans
  apply entrySum_mul_left_lower
  intro v u hp
  have hv := (enter.append p).target_mem (by omega)
    (show 0 < (enter.append p).countMatrix v u by rwa [count_append])
  obtain ⟨x,_,hx⟩ := leave.completes v hv
  exact hx.trans_le (Finset.single_le_sum (f := fun k => leave.countMatrix k v)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

private theorem word_congr {f g : ℕ → Matrix S S ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    matrixWord f n = matrixWord g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matrixWord,matrixWord,h n (by omega),ih (fun i hi => h i (by omega))]

theorem indexed (p : GuardPath r g h n) :
    ∃ (gs : ℕ → Snapshot S) (es : ℕ → Template A S),
      gs 0 = g ∧ gs n = h ∧ (∀ i < n, Step r (gs i) (gs (i+1)) (es i)) ∧
      p.countMatrix = matrixWord (fun i => templateMatrix (es i)) n := by
  induction p with
  | nil => exact ⟨fun _ => g, fun _ => ∅,rfl,rfl,by simp,rfl⟩
  | @snoc h j n p e H ih =>
    obtain ⟨gs,es,hstart,hend,hstep,hcount⟩ := ih
    let gs' (i : ℕ) := if i ≤ n then gs i else j
    let es' (i : ℕ) := if i < n then es i else e
    refine ⟨gs',es',by simp [gs',hstart],by simp [gs'],?_,?_⟩
    · intro i hi
      by_cases hh : i < n
      · simpa [gs',es',hh,hh.le,hh] using hstep i hh
      · have he : i = n := by omega
        subst i
        simpa [gs',es',hend] using H
    · rw [countMatrix, hcount, matrixWord, word_congr (g := fun i => templateMatrix (es' i))
        (fun i hi => by simp [es',hi])]
      simp [es']

theorem closed_count {s t : S} (p : GuardPath r (initial s) (initial t) n) (hn : 0 < n)
    (hr : ∀ a, r a a) :
    ∃ E : Edges A S, Code r E n s t ∧ Trimmed E s t n ∧
      entrySum p.countMatrix = Fintype.card (AcceptedWord E n s t) := by
  obtain ⟨gs,es,hs,ht,hstep,hmat⟩ := p.indexed
  let R : Run r s t n gs es := ⟨hs,ht,hstep⟩
  have hcode := R.code hr
  refine ⟨templateEdges es,hcode,⟨?_,?_⟩,?_⟩
  · intro i hi u hu
    exact R.productive hi ((R.reachable hi u).mp hu)
  · intro i hi u a v he
    exact (R.reachable hi.le u).mpr ((R.step i hi).input he)
  · rw [accepted_card_eq_block hcode, ← templateWord_block es, ← hmat]
    have hrow (v : S) : (∑ u, p.countMatrix v u) = p.countMatrix v s := by
      rw [Finset.sum_eq_single s]
      · intro u _ hne
        by_contra hz
        exact hne (Finset.mem_singleton.mp (p.source_mem hn (Nat.pos_of_ne_zero hz)))
      · simp
    unfold entrySum
    simp_rw [hrow]
    rw [Finset.sum_eq_single t]
    · intro v _ hne
      by_contra hz
      exact hne (Finset.mem_singleton.mp (p.target_mem hn (Nat.pos_of_ne_zero hz)))
    · simp

end GuardPath

#print axioms GuardPath.padding_ge
#print axioms GuardPath.closed_count

end Width.GuardGrowth
