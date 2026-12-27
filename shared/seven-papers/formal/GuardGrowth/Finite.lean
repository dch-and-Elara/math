import GuardGrowth.Paths

namespace Width.GuardGrowth

open scoped Matrix Classical

variable {A S : Type*}

def HasPath (r : A → A → Prop) (g h : Snapshot S) : Prop :=
  ∃ n, Nonempty (GuardPath r g h n)

theorem HasPath.refl (r : A → A → Prop) (g : Snapshot S) : HasPath r g g := ⟨0,⟨.nil g⟩⟩

theorem HasPath.trans {r : A → A → Prop} {g h j : Snapshot S}
    (hp : HasPath r g h) (hq : HasPath r h j) : HasPath r g j := by
  obtain ⟨n,⟨p⟩⟩ := hp
  obtain ⟨m,⟨q⟩⟩ := hq
  exact ⟨n+m,⟨p.append q⟩⟩

def Live (r : A → A → Prop) (s : S) (g : Snapshot S) : Prop :=
  HasPath r (initial s) g ∧ HasPath r g (initial s)

abbrev GuardNode (r : A → A → Prop) (s : S) := {g : Snapshot S // Live r s g}

abbrev GuardLetter (r : A → A → Prop) (s : S) :=
  {p : GuardNode r s × GuardNode r s × Template A S // Step r p.1.val p.2.1.val p.2.2}

noncomputable instance [Fintype S] (r : A → A → Prop) (s : S) : Fintype (GuardNode r s) :=
  Fintype.ofFinite _

noncomputable instance [Fintype A] [Fintype S] (r : A → A → Prop) (s : S) :
    Fintype (GuardLetter r s) := Fintype.ofFinite _

def baseNode (r : A → A → Prop) (s : S) : GuardNode r s :=
  ⟨initial s, HasPath.refl _ _, HasPath.refl _ _⟩

theorem single_step (r : A → A → Prop) (s : S) (a : A) :
    Step r (initial s) (initial s) ({(s,a,s)} : Template A S) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u b v h
    have hu := congrArg Prod.fst (Finset.mem_singleton.mp h)
    exact Finset.mem_singleton.mpr hu
  · intro u hu
    have he : u = s := Finset.mem_singleton.mp hu
    subst u
    exact ⟨a,s,Finset.mem_singleton_self _⟩
  · intro v
    constructor
    · intro hv
      have he : v = s := Finset.mem_singleton.mp hv
      subst v
      exact ⟨s,a,Finset.mem_singleton_self _⟩
    · rintro ⟨u,b,h⟩
      exact Finset.mem_singleton.mpr (congrArg (Prod.snd ∘ Prod.snd) (Finset.mem_singleton.mp h))
  · intro x y
    simp only [Finset.notMem_empty, false_or, false_iff]
    rintro ⟨u,v,b,c,hb,hc,_,_,hne⟩
    exact hne ((congrArg Prod.snd (Finset.mem_singleton.mp hb)).trans
      (congrArg Prod.snd (Finset.mem_singleton.mp hc)).symm)
  · intro v
    exact Finset.notMem_empty _

def loopLetter (r : A → A → Prop) (s : S) (a : A) : GuardLetter r s :=
  ⟨(baseNode r s, baseNode r s, {(s,a,s)}), single_step r s a⟩

namespace GuardPath

variable {r : A → A → Prop} {g h j : Snapshot S} {n : ℕ}

def nodes : {h : Snapshot S} → {n : ℕ} → GuardPath r g h n → List (Snapshot S)
  | _, _, .nil _ => [g]
  | j, _, .snoc p _ _ => p.nodes ++ [j]

theorem nodes_length (p : GuardPath r g h n) : p.nodes.length = n + 1 := by
  induction p with
  | nil => rfl
  | snoc p e H ih => simp [nodes, ih]

theorem through (p : GuardPath r g h n) {j : Snapshot S} (hj : j ∈ p.nodes) :
    ∃ a b, a + b = n ∧ Nonempty (GuardPath r g j a) ∧ Nonempty (GuardPath r j h b) := by
  induction p with
  | nil =>
    have he : j = g := by simpa [nodes] using hj
    subst j
    exact ⟨0,0,rfl,⟨.nil _⟩,⟨.nil _⟩⟩
  | @snoc h k n p e H ih =>
    simp only [nodes, List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · obtain ⟨a,b,he,P,⟨Q⟩⟩ := ih hj
      exact ⟨a,b+1,by omega,P,⟨.snoc Q e H⟩⟩
    · exact ⟨n+1,0,rfl,⟨.snoc p e H⟩,⟨.nil _⟩⟩

theorem live_of_mem_nodes {s : S} (p : GuardPath r g h n) (hg : Live r s g)
    (hh : Live r s h) {j} (hj : j ∈ p.nodes) : Live r s j := by
  obtain ⟨a,b,_,P,Q⟩ := p.through hj
  exact ⟨hg.1.trans ⟨a,P⟩, (show HasPath r j h from ⟨b,Q⟩).trans hh.2⟩

theorem nodup_of_shortest (p : GuardPath r g h n)
    (hmin : ∀ k, Nonempty (GuardPath r g h k) → n ≤ k) : p.nodes.Nodup := by
  induction p with
  | nil => simp [nodes]
  | @snoc h j n p e H ih =>
    change (p.nodes ++ [j]).Nodup
    apply List.nodup_append.mpr
    refine ⟨ih (fun k ⟨q⟩ => by have he := hmin (k+1) ⟨.snoc q e H⟩; omega),
      by simp, ?_⟩
    intro v hv x hx he
    have he' : x = j := by simpa using hx
    subst x
    subst v
    obtain ⟨a,b,he,P,_⟩ := p.through hv
    have := hmin a P
    omega

theorem short_connection [Fintype S] {s : S} (g h : GuardNode r s)
    (hp : HasPath r g.val h.val) :
    ∃ n ≤ Fintype.card (GuardNode r s), Nonempty (GuardPath r g.val h.val n) := by
  let k := Nat.find hp
  obtain ⟨p⟩ := Nat.find_spec hp
  have hnodup := p.nodup_of_shortest (fun n hn => Nat.find_min' hp hn)
  let fn (i : Fin p.nodes.length) : GuardNode r s :=
    ⟨p.nodes.get i, p.live_of_mem_nodes g.property h.property (List.get_mem p.nodes i)⟩
  have hinj : Function.Injective fn := by
    intro a b he
    exact (List.nodup_iff_injective_get.mp hnodup) (congrArg Subtype.val he)
  have hle := Fintype.card_le_of_injective fn hinj
  rw [Fintype.card_fin, p.nodes_length] at hle
  exact ⟨k,by omega,⟨p⟩⟩

end GuardPath

variable [Fintype A] [Fintype S] {r : A → A → Prop} {s : S}

def GuardLetter.source (e : GuardLetter r s) : GuardNode r s := e.val.1
def GuardLetter.target (e : GuardLetter r s) : GuardNode r s := e.val.2.1
def GuardLetter.template (e : GuardLetter r s) : Template A S := e.val.2.2

noncomputable def GuardLetter.lifted (e : GuardLetter r s) :
    Matrix (GuardNode r s × S) (GuardNode r s × S) ℕ :=
  matrixLift e.source e.target (templateMatrix e.template)

theorem exists_path_of_product (e : ℕ → GuardLetter r s) (n : ℕ)
    (hne : matrixWord (fun i => (e i).lifted) (n+1) ≠ 0) :
    ∃ p : GuardPath r (e 0).source.val (e n).target.val (n+1),
      matrixWord (fun i => (e i).lifted) (n+1) = matrixLift (e 0).source (e n).target p.countMatrix := by
  induction n with
  | zero =>
    exact ⟨.snoc (.nil _) (e 0).template (e 0).property, by simp [matrixWord, GuardLetter.lifted, GuardPath.countMatrix]⟩
  | succ n ih =>
    have hprev : matrixWord (fun i => (e i).lifted) (n+1) ≠ 0 := by
      intro hz
      exact hne (by rw [matrixWord, hz, mul_zero])
    obtain ⟨p,hp⟩ := ih hprev
    have hmatch : (e n).target = (e (n+1)).source := by
      by_contra h
      apply hne
      rw [matrixWord,hp,GuardLetter.lifted,matrixLift_mul_ne _ _ _ _ h]
    let H : Step r (e n).target.val (e (n+1)).target.val (e (n+1)).template :=
      hmatch ▸ (e (n+1)).property
    refine ⟨p.snoc (e (n+1)).template H, ?_⟩
    rw [matrixWord,hp,GuardLetter.lifted,← hmatch,matrixLift_mul]
    rfl

#print axioms GuardPath.short_connection
#print axioms exists_path_of_product

theorem Run.path_count {r : A → A → Prop} {s t : S} {n : ℕ} {g : ℕ → Snapshot S} {e}
    (R : Run r s t n g e) : ∃ p : GuardPath r (initial s) (initial t) n,
      p.countMatrix = matrixWord (fun i => templateMatrix (e i)) n := by
  suffices H : ∀ i ≤ n, ∃ p : GuardPath r (initial s) (g i) i,
      p.countMatrix = matrixWord (fun i => templateMatrix (e i)) i by
    have h := H n le_rfl
    rwa [R.finish] at h
  intro i hi
  induction i with
  | zero =>
    have h : ∃ p : GuardPath r (initial s) (initial s) 0,
        p.countMatrix = matrixWord (fun i => templateMatrix (e i)) 0 := ⟨.nil _, rfl⟩
    rwa [R.start]
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    exact ⟨.snoc p (e i) (R.step i (by omega)), by simp [GuardPath.countMatrix,matrixWord,hp]⟩

private theorem matrixWord_equal_prefix {J : Type*} [Fintype J] [DecidableEq J]
    {f g : ℕ → Matrix J J ℕ} {n} (h : ∀ i < n, f i = g i) :
    matrixWord f n = matrixWord g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matrixWord,matrixWord,h n (by omega),ih (fun i hi => h i (by omega))]

theorem GuardPath.exists_product {r : A → A → Prop} {s : S} {g h : Snapshot S} {n}
    (p : GuardPath r g h n) (hg : Live r s g) (hh : Live r s h) (hn : 0 < n) :
    ∃ e : ℕ → GuardLetter r s,
      matrixWord (fun i => (e i).lifted) n =
        matrixLift (⟨g,hg⟩ : GuardNode r s) ⟨h,hh⟩ p.countMatrix := by
  induction p with
  | nil => omega
  | @snoc h j n p e H ih =>
    have hmid : Live r s h :=
      ⟨hg.1.trans ⟨n,⟨p⟩⟩, (show HasPath r h j from ⟨1,⟨.snoc (.nil _) e H⟩⟩).trans hh.2⟩
    let last : GuardLetter r s := ⟨(⟨h,hmid⟩, ⟨j,hh⟩, e),H⟩
    by_cases hn0 : n = 0
    · subst n
      cases p
      exact ⟨fun _ => last, by simp [matrixWord, GuardPath.countMatrix, GuardLetter.lifted, last,
        GuardLetter.source, GuardLetter.target, GuardLetter.template]⟩
    · obtain ⟨f,hf⟩ := ih hmid (Nat.pos_of_ne_zero hn0)
      let f' (i : ℕ) := if i < n then f i else last
      refine ⟨f',?_⟩
      rw [matrixWord, matrixWord_equal_prefix (g := fun i => (f i).lifted)
        (fun i hi => by simp [f',hi]), hf]
      have hlast : (f' n).lifted = matrixLift (⟨h,hmid⟩ : GuardNode r s) ⟨j,hh⟩ (templateMatrix e) := by
        simp [f',last,GuardLetter.lifted,GuardLetter.source,GuardLetter.target,GuardLetter.template]
      rw [hlast, matrixLift_mul]
      rfl

end Width.GuardGrowth
