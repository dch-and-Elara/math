import Width.Compression
import Width.Guard

namespace Width

variable {A S : Type*} {E : Edges A S}

theorem block_eq_of_confusable {r : A → A → Prop} {n i m : ℕ} {s t u v : S}
    (C : Code r E n s t) (hr : ∀ a, r a a)
    (hu : Reachable E s i u) (hv : Productive E n t (i+m) v)
    {p q : Path A S} (hp : p.length = m) (hq : q.length = m)
    (hP : Walk E i u p v) (hQ : Walk E i u q v) (h : Confusable r p q) : p = q := by
  obtain ⟨a,ha,hA⟩ := hu
  obtain ⟨b,hb,hB⟩ := hv
  have hAP := walk_append hA (q := p) (t := v) (by simpa [ha] using hP)
  have hAQ := walk_append hA (q := q) (t := v) (by simpa [ha] using hQ)
  have hAPB := walk_append hAP (q := b) (t := t) (by simpa [ha,hp] using hB)
  have hAQB := walk_append hAQ (q := b) (t := t) (by simpa [ha,hq] using hB)
  have heq := C.eq_of_confusable (by simpa [ha,hp,Nat.add_assoc] using hb)
    (by simpa [ha,hq,Nat.add_assoc] using hb) hAPB hAQB
    (confusable_append (confusable_append (confusable_self hr a) h) (confusable_self hr b))
  exact (List.append_right_inj a).mp ((List.append_left_inj b).mp (by simpa [List.append_assoc] using heq))

theorem forall₂_ofFn {r : A → A → Prop} {m : ℕ} {a b : Fin m → A}
    (h : ∀ j, r (a j) (b j)) : List.Forall₂ r (List.ofFn a) (List.ofFn b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (fun j => h j.succ))

/-- Distinct paths between these endpoints must be separated by a letter. -/
theorem segment_separated {r : A → A → Prop} {n i m : ℕ} {s t u v : S}
    (C : Code r E n s t) (hr : ∀ a, r a a)
    (hu : Reachable E s i u) (hv : Productive E n t (i+m) v)
    {p q : Segment E i m u v} (hne : p ≠ q) :
    ∃ j, ¬ r (p.val j).1 (q.val j).1 := by
  classical
  by_contra! h
  apply hne
  apply Subtype.ext
  apply List.ofFn_injective
  apply block_eq_of_confusable C hr hu hv (by simp) (by simp) p.property q.property
  simp only [Confusable, word, List.map_ofFn]
  exact forall₂_ofFn h


/-- The active states are exactly the states occurring on successful paths. -/
def Active (E : Edges A S) (n : ℕ) (s t : S) (i : ℕ) (u : S) : Prop :=
  Reachable E s i u ∧ Productive E n t i u

/-- Compression through a cut of width one is scalar multiplication. -/
theorem block_mul_at_singleton [Fintype A] [Fintype S] {m k n : ℕ} {s t u v : S}
    (hu : ∀ w, Active E n s t m w → w = u)
    (hv : Productive E n t (m+k) v) :
    block E 0 (m+k) v s = block E m k v u * block E 0 m u s := by
  classical
  rw [block_add, Matrix.mul_apply]
  simp only [Nat.zero_add]
  rw [Finset.sum_eq_single u]
  · intro w _ hw
    by_cases hempty : IsEmpty (Segment E 0 m s w)
    · have : block E 0 m w s = 0 := by
        let := hempty
        simp [block]
      simp [this]
    · have hreach : Reachable E s m w := by
        let ⟨p⟩ := not_isEmpty_iff.mp hempty
        exact ⟨List.ofFn p.val, by simp, p.property⟩
      have hempty' : IsEmpty (Segment E m k w v) := by
        refine ⟨fun p => hw (hu w ⟨hreach, ?_⟩)⟩
        obtain ⟨f,hfl,hf⟩ := hv
        refine ⟨List.ofFn p.val ++ f, by simpa [← Nat.add_assoc] using hfl, ?_⟩
        exact walk_append p.property (by simpa using hf)
      let := hempty'
      simp [block]
  · simp

def AcceptedWord (E : Edges A S) (n : ℕ) (s t : S) :=
  {a : Fin n → A // ∃ p : Segment E 0 n s t, ∀ j, (p.val j).1 = a j}

noncomputable instance [Fintype A] (E : Edges A S) (n : ℕ) (s t : S) :
    Fintype (AcceptedWord E n s t) := by
  classical
  unfold AcceptedWord
  infer_instance

theorem accepted_card_eq_block [Fintype A] [Fintype S] {r : A → A → Prop}
    {n : ℕ} {s t : S} (C : Code r E n s t) :
    Fintype.card (AcceptedWord E n s t) = block E 0 n t s := by
  classical
  let spell : Segment E 0 n s t → AcceptedWord E n s t :=
    fun p => ⟨fun j => (p.val j).1, ⟨p, fun _ => rfl⟩⟩
  have hinj : Function.Injective spell := by
    intro p q h
    apply Subtype.ext
    apply List.ofFn_injective
    apply C.unambiguous (by simp) (by simp) p.property q.property
    simpa only [word, List.map_ofFn, Function.comp_def] using
      congrArg (fun a : AcceptedWord E n s t => List.ofFn a.val) h
  have hsurj : Function.Surjective spell := by
    rintro ⟨a,p,hp⟩
    exact ⟨p, Subtype.ext (funext hp)⟩
  exact (Fintype.card_congr (Equiv.ofBijective spell ⟨hinj,hsurj⟩)).symm

end Width

