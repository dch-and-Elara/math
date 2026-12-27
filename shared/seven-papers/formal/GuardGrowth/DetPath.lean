import GuardGrowth.Gap

namespace Width.GuardGrowth.Det

open scoped Classical Matrix BigOperators

variable {A S : Type*} {r : A → A → Prop} {g h j : Snapshot S} {n m : ℕ}

/-- At most one target per source and letter. Missing letters are allowed. -/
def Functional (e : Template A S) : Prop :=
  ∀ u a v w, (u,a,v) ∈ e → (u,a,w) ∈ e → v = w

def Deterministic (E : Edges A S) (n : ℕ) : Prop :=
  ∀ i < n, ∀ u a v w, E i u a v → E i u a w → v = w

def Good : {h : Snapshot S} → {n : ℕ} → GuardPath r g h n → Prop
  | _, _, .nil _ => True
  | _, _, .snoc p e _ => Good p ∧ Functional e

theorem Good.append {p : GuardPath r g h n} {q : GuardPath r h j m}
    (hp : Good p) (hq : Good q) : Good (p.append q) := by
  induction q with
  | nil => exact hp
  | snoc q e H ih => exact ⟨ih hq.1,hq.2⟩

theorem single_good (s : S) (a : A) : Functional {(s,a,s)} := by
  intro u b v w hv hw
  have he := (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm
  exact (Prod.mk.inj (Prod.mk.inj he).2).2

section Counts
variable [Fintype A] [Fintype S]

/-- In Width's convention the source indexes a column, hence this is the
source-row estimate in the manuscript. The projection to letters is injective. -/
theorem template_column_le {e : Template A S} (he : Functional e) (u : S) :
    (∑ v, templateMatrix e v u) ≤ Fintype.card A := by
  let T (v : S) := {a : A // (u,a,v) ∈ e}
  let f : Sigma T → A := fun p => p.2.val
  have hinj : Function.Injective f := by
    rintro ⟨v,⟨a,ha⟩⟩ ⟨w,⟨b,hb⟩⟩ h
    change a = b at h
    subst b
    have hv := he u a v w ha hb
    subst w
    rfl
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sigma] at h
  exact h

theorem column_le {p : GuardPath r g h n} (hp : Good p) (u : S) :
    (∑ v, p.countMatrix v u) ≤ Fintype.card A ^ n := by
  induction p with
  | nil => simp [GuardPath.countMatrix, Matrix.one_apply]
  | @snoc h j n p e H ih =>
    simp only [GuardPath.countMatrix,Matrix.mul_apply]
    rw [Finset.sum_comm,pow_succ']
    calc
      _ = ∑ k, (∑ v, templateMatrix e v k) * p.countMatrix k u := by simp [Finset.sum_mul]
      _ ≤ ∑ k, Fintype.card A * p.countMatrix k u :=
        Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (template_column_le hp.2 k))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (ih hp.1)

theorem sum_le {p : GuardPath r g h n} (hp : Good p) :
    entrySum p.countMatrix ≤ Fintype.card S * Fintype.card A ^ n := by
  calc
    entrySum p.countMatrix = ∑ u, ∑ v, p.countMatrix v u :=
      Finset.sum_comm (f := fun v u => p.countMatrix v u)
    _ ≤ ∑ _ : S, Fintype.card A ^ n := Finset.sum_le_sum (fun u _ => column_le hp u)
    _ = _ := by simp

end Counts

/-- Reachability restricted to deterministic templates, before trimming. -/
def Can (r : A → A → Prop) (g h : Snapshot S) : Prop :=
  ∃ n, ∃ p : GuardPath r g h n, Good p

theorem Can.refl (r : A → A → Prop) (g : Snapshot S) : Can r g g := ⟨0,.nil _,trivial⟩

theorem Can.trans (hp : Can r g h) (hq : Can r h j) : Can r g j := by
  obtain ⟨n,p,hp⟩ := hp
  obtain ⟨m,q,hq⟩ := hq
  exact ⟨n+m,p.append q,hp.append hq⟩

def Live (r : A → A → Prop) (s : S) (g : Snapshot S) : Prop :=
  Can r (initial s) g ∧ Can r g (initial s)

abbrev Node (r : A → A → Prop) (s : S) := {g : Snapshot S // Live r s g}

noncomputable instance [Fintype S] (r : A → A → Prop) (s : S) : Fintype (Node r s) :=
  Fintype.ofFinite _

def base (r : A → A → Prop) (s : S) : Node r s :=
  ⟨initial s, Can.refl _ _, Can.refl _ _⟩

theorem Good.through {p : GuardPath r g h n} (hp : Good p) (hj : j ∈ p.nodes) :
    ∃ a ≤ n, (∃ q : GuardPath r g j a, Good q) ∧ Can r j h := by
  induction p with
  | nil =>
    have he : j = g := by simpa [GuardPath.nodes] using hj
    subst j
    exact ⟨0,le_rfl,⟨.nil _,trivial⟩,Can.refl _ _⟩
  | @snoc h k n p e H ih =>
    simp only [GuardPath.nodes,List.mem_append,List.mem_singleton] at hj
    rcases hj with hj | rfl
    · obtain ⟨a,ha,P,Q⟩ := ih hp.1 hj
      exact ⟨a,by omega,P,Q.trans ⟨1,.snoc (.nil _) e H,trivial,hp.2⟩⟩
    · exact ⟨n+1,le_rfl,⟨.snoc p e H,hp⟩,Can.refl _ _⟩

theorem Good.nodup {p : GuardPath r g h n} (hp : Good p)
    (hmin : ∀ k, (∃ q : GuardPath r g h k, Good q) → n ≤ k) : p.nodes.Nodup := by
  induction p with
  | nil => simp [GuardPath.nodes]
  | @snoc h j n p e H ih =>
    change (p.nodes ++ [j]).Nodup
    apply List.nodup_append.mpr
    refine ⟨ih hp.1 (fun k ⟨q,hq⟩ => Nat.le_of_succ_le_succ
      (hmin (k+1) ⟨.snoc q e H,hq,hp.2⟩)),by simp,?_⟩
    intro v hv x hx he
    have he' : x = j := by simpa using hx
    subst x v
    obtain ⟨a,ha,P,_⟩ := Good.through (p := p) hp.1 hv
    have := hmin a P
    omega

theorem short_connection [Fintype S] {s : S} (g h : Node r s) (hc : Can r g.val h.val) :
    ∃ n ≤ Fintype.card (Node r s), ∃ p : GuardPath r g.val h.val n, Good p := by
  unfold Can at hc
  obtain ⟨p,hp⟩ := Nat.find_spec hc
  have hnodup := hp.nodup (fun n hn => Nat.find_min' hc hn)
  have hlive (i : Fin p.nodes.length) : Live r s (p.nodes.get i) := by
    obtain ⟨a,_,P,Q⟩ := hp.through (List.get_mem p.nodes i)
    exact ⟨g.property.1.trans ⟨a,P⟩,Q.trans h.property.2⟩
  let f (i : Fin p.nodes.length) : Node r s := ⟨p.nodes.get i,hlive i⟩
  have hi : Function.Injective f := fun _ _ he =>
    (List.nodup_iff_injective_get.mp hnodup) (congrArg Subtype.val he)
  have hle := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin,p.nodes_length] at hle
  exact ⟨Nat.find hc,by omega,p,hp⟩

#print axioms template_column_le
#print axioms sum_le
#print axioms short_connection

end Width.GuardGrowth.Det