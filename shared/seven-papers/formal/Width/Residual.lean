import Width.Result
import Mathlib.Data.Finset.Powerset

open Set

namespace Width

variable {A S : Type*}

/-- Boolean language semantics, allowing any number of paths for a word. -/
def Reads (E : Edges A S) : ℕ → S → List A → S → Prop
  | _, s, [], t => s = t
  | i, s, a :: w, t => ∃ u, E i s a u ∧ Reads E (i+1) u w t

theorem reads_iff_walk {E : Edges A S} {i : ℕ} {s t : S} (w : List A) :
    Reads E i s w t ↔ ∃ p : Path A S, word p = w ∧ Walk E i s p t := by
  induction w generalizing i s with
  | nil =>
    constructor
    · intro h
      exact ⟨[],rfl,h⟩
    · rintro ⟨p,hp,hw⟩
      cases p with
      | nil => exact hw
      | cons a p => simp [word] at hp
  | cons a w ih =>
    constructor
    · rintro ⟨u,hu,hw⟩
      obtain ⟨p,hp,hP⟩ := (ih (i := i+1) (s := u)).mp hw
      exact ⟨(a,u)::p, by simp [word, show p.map Prod.fst = w from hp], ⟨hu,hP⟩⟩
    · rintro ⟨p,hp,hw⟩
      cases p with
      | nil => simp [word] at hp
      | cons au p =>
        obtain ⟨b,u⟩ := au
        have h : b :: word p = a :: w := hp
        obtain ⟨rfl,he⟩ := List.cons.inj h
        exact ⟨u,hw.1,(ih (i := i+1) (s := u)).mpr ⟨p,he,hw.2⟩⟩

theorem word_length (p : Path A S) : (word p).length = p.length := by simp [word]

theorem reads_append {E : Edges A S} (v w : List A) (i : ℕ) (s t : S) :
    Reads E i s (v ++ w) t ↔ ∃ u, Reads E i s v u ∧ Reads E (i+v.length) u w t := by
  induction v generalizing i s with
  | nil =>
    constructor
    · intro h
      exact ⟨s,rfl,by simpa using h⟩
    · rintro ⟨u,h,h'⟩
      change s = u at h
      subst u
      simpa using h'
  | cons a v ih =>
    constructor
    · rintro ⟨u,h,hw⟩
      obtain ⟨q,hv,hq⟩ := (ih (i+1) u).mp hw
      exact ⟨q,⟨u,h,hv⟩,by
        simpa only [List.length_cons, show i+(v.length+1)=i+1+v.length by omega] using hq⟩
    · rintro ⟨q,⟨u,hu,hv⟩,hq⟩
      exact ⟨u,hu,(ih (i+1) u).mpr ⟨q,hv,by
        simpa only [List.length_cons, show i+(v.length+1)=i+1+v.length by omega] using hq⟩⟩

theorem reads_reachable {E : Edges A S} {s u : S} {v : List A}
    (h : Reads E 0 s v u) : Reachable E s v.length u := by
  obtain ⟨p,hp,hP⟩ := (reads_iff_walk v).mp h
  exact ⟨p, (word_length p).symm.trans (congrArg List.length hp),hP⟩

theorem reads_productive {E : Edges A S} {i n : ℕ} {u t : S} {w : List A}
    (h : Reads E i u w t) (hlen : i+w.length=n) : Productive E n t i u := by
  obtain ⟨p,hp,hP⟩ := (reads_iff_walk w).mp h
  exact ⟨p,by rw [← word_length p,hp,hlen],hP⟩

theorem reads_ofFn_iff_segment {E : Edges A S} {n : ℕ} {s t : S} (a : Fin n → A) :
    Reads E 0 s (List.ofFn a) t ↔ ∃ p : Segment E 0 n s t, ∀ j, (p.val j).1 = a j := by
  rw [reads_iff_walk]
  constructor
  · rintro ⟨p,hp,hw⟩
    have hn : p.length = n := (word_length p).symm.trans (by rw [hp,List.length_ofFn])
    let v : Fin n → A × S := fun j => p.get (Fin.cast hn.symm j)
    have he : List.ofFn v = p := by
      subst n
      simp [v]
    refine ⟨⟨v,by simpa [he] using hw⟩,?_⟩
    have hm : List.ofFn (Prod.fst ∘ v) = List.ofFn a := by
      rw [← List.map_ofFn, he]
      exact hp
    exact fun j => congrFun (List.ofFn_injective hm) j
  · rintro ⟨p,h⟩
    exact ⟨List.ofFn p.val,by
      have hfun : Prod.fst ∘ p.val = a := funext h
      simp [word,List.map_ofFn,hfun],p.property⟩

abbrev BoundedWord (A : Type*) (n : ℕ) := {w : List A // w.length ≤ n}

instance [Finite A] (n : ℕ) : Finite (BoundedWord A n) := by
  classical
  let enc : BoundedWord A n → Σ k : Fin (n+1), Fin k.val → A :=
    fun w => ⟨⟨w.val.length,Nat.lt_succ_of_le w.property⟩,w.val.get⟩
  refine Finite.of_injective enc ?_
  intro x y h
  apply Subtype.ext
  have h' := congrArg (fun p : Σ k : Fin (n+1), Fin k.val → A => List.ofFn p.2) h
  simpa only [enc,List.ofFn_get] using h'

/-- Residual languages, all represented as sets of bounded-length words. -/
def ResidualState (A : Type*) (n : ℕ) :=
  {R : Set (List A) // ∀ w ∈ R, w.length ≤ n}

instance [Finite A] (n : ℕ) : Finite (ResidualState A n) := by
  let enc : ResidualState A n → Set (BoundedWord A n) := fun R => Subtype.val ⁻¹' R.val
  refine Finite.of_injective enc ?_
  intro R Q h
  apply Subtype.ext
  ext w
  constructor
  · intro hw
    have h' : (⟨w,R.property _ hw⟩ : BoundedWord A n) ∈ enc R := hw
    rw [h] at h'
    exact h'
  · intro hw
    have h' : (⟨w,Q.property _ hw⟩ : BoundedWord A n) ∈ enc Q := hw
    rw [← h] at h'
    exact h'

noncomputable instance [Finite A] (n : ℕ) : Fintype (ResidualState A n) := Fintype.ofFinite _

def residual (R : ResidualState A n) (v : List A) : ResidualState A n :=
  ⟨{w | v ++ w ∈ R.val},fun w hw => by
    have h := R.property (v ++ w) hw
    simp only [List.length_append] at h
    omega⟩

def residualStart (L : Set (List A)) (hL : ∀ w ∈ L, w.length = n) : ResidualState A n :=
  ⟨L,fun w hw => (hL w hw).le⟩

def residualFinish (A : Type*) (n : ℕ) : ResidualState A n :=
  ⟨{[]},by intro w hw; have he : w = [] := hw; subst w; exact Nat.zero_le _⟩

def residualEdges (A : Type*) (n : ℕ) : Edges A (ResidualState A n) :=
  fun _ R a Q => Q = residual R [a]

theorem residual_nil (R : ResidualState A n) : residual R [] = R :=
  Subtype.ext rfl

theorem residual_append (R : ResidualState A n) (v w : List A) :
    residual (residual R v) w = residual R (v ++ w) := by
  apply Subtype.ext
  ext z
  exact (by simp [residual,List.append_assoc])

theorem reads_residual (i : ℕ) (R Q : ResidualState A n) (v : List A) :
    Reads (residualEdges A n) i R v Q ↔ Q = residual R v := by
  induction v generalizing i R with
  | nil =>
    change R = Q ↔ Q = residual R []
    rw [residual_nil,eq_comm]
  | cons a w ih =>
    constructor
    · rintro ⟨U,rfl,h⟩
      exact ((ih _ _).mp h).trans (residual_append R [a] w)
    · intro h
      refine ⟨residual R [a],rfl,(ih _ _).mpr ?_⟩
      simpa [residual_append] using h

theorem residual_accepts {L : Set (List A)} {n : ℕ} (hL : ∀ w ∈ L, w.length = n)
    {v : List A} (hv : v.length = n) :
    Reads (residualEdges A n) 0 (residualStart L hL) v (residualFinish A n) ↔ v ∈ L := by
  rw [reads_residual]
  constructor
  · intro he
    have hnil : ([] : List A) ∈ (residualFinish A n).val := by simp [residualFinish]
    rw [he] at hnil
    simpa [residual,residualStart] using hnil
  · intro h
    apply Subtype.ext
    ext q
    change q ∈ ({[]} : Set (List A)) ↔ v ++ q ∈ L
    constructor
    · intro hq
      have hq' : q = [] := hq
      simpa [hq'] using h
    · intro hq
      have hl := hL _ hq
      rw [List.length_append,hv] at hl
      exact List.length_eq_zero_iff.mp (by omega)

def IndependentLanguage (r : A → A → Prop) (L : Set (List A)) : Prop :=
  ∀ v ∈ L, ∀ w ∈ L, List.Forall₂ r v w → v = w

theorem residual_paths_unique {n i : ℕ} {R Q U : ResidualState A n}
    {p q : Path A (ResidualState A n)} (hP : Walk (residualEdges A n) i R p Q)
    (hQ : Walk (residualEdges A n) i R q U) (hword : word p = word q) : p = q := by
  induction p generalizing q i R with
  | nil =>
    cases q with
    | nil => rfl
    | cons a q => simp [word] at hword
  | cons a p ih =>
    cases q with
    | nil => simp [word] at hword
    | cons b q =>
      have h : a.1 :: word p = b.1 :: word q := hword
      obtain ⟨hab,hw⟩ := List.cons.inj h
      have hR : a.2 = b.2 := hP.1.trans (by simpa only [hab] using hQ.1.symm)
      have hpq := ih hP.2 (hR.symm ▸ hQ.2) hw
      rw [hpq, Prod.ext hab hR]

theorem residual_code {r : A → A → Prop} {L : Set (List A)} {n : ℕ}
    (hL : ∀ w ∈ L, w.length = n) (hind : IndependentLanguage r L) :
    Code r (residualEdges A n) n (residualStart L hL) (residualFinish A n) where
  unambiguous _ _ hP hQ hw := residual_paths_unique hP hQ hw
  independent hp hq hP hQ hc := by
    have hv := (residual_accepts hL ((word_length _).trans hp)).mp
      ((reads_iff_walk _).mpr ⟨_,rfl,hP⟩)
    have hw := (residual_accepts hL ((word_length _).trans hq)).mp
      ((reads_iff_walk _).mpr ⟨_,rfl,hQ⟩)
    exact hind _ hv _ hw hc

theorem residual_active_prefix {L : Set (List A)} {n i : ℕ}
    {hL : ∀ w ∈ L, w.length = n}
    (R : CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i) :
    ∃ v : List A, v.length = i ∧ ∀ w, w ∈ R.val.val ↔ v ++ w ∈ L := by
  obtain ⟨p,hp,hP⟩ := R.property.1
  have he := (reads_residual 0 (residualStart L hL) R.val (word p)).mp
    ((reads_iff_walk _).mpr ⟨p,rfl,hP⟩)
  exact ⟨word p,(word_length p).trans hp,fun w => by rw [he]; rfl⟩

theorem residual_active_nonempty {L : Set (List A)} {n i : ℕ}
    {hL : ∀ w ∈ L, w.length = n}
    (R : CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i) :
    R.val.val.Nonempty := by
  obtain ⟨p,_,hP⟩ := R.property.2
  have he := (reads_residual i R.val (residualFinish A n) (word p)).mp
    ((reads_iff_walk _).mpr ⟨p,rfl,hP⟩)
  have hnil : ([] : List A) ∈ (residualFinish A n).val := by simp [residualFinish]
  rw [he] at hnil
  exact ⟨word p,by simpa [residual] using hnil⟩


/-- Residuals determined by unions of suffix languages indexed by a finite
    set of states have at most as many possibilities as state subsets. -/
theorem residual_width_le_of_union [Fintype A] {U : Type*} [Fintype U]
    {L : Set (List A)} {n i : ℕ} (hL : ∀ w ∈ L, w.length = n)
    (reach : List A → U → Prop) (suffix : U → List A → Prop)
    (hunion : ∀ v, v.length = i → ∀ w, v ++ w ∈ L ↔ ∃ u, reach v u ∧ suffix u w) :
    Fintype.card (CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i) ≤
      2 ^ Fintype.card U := by
  classical
  let R := CutState (residualEdges A n) n (residualStart L hL) (residualFinish A n) i
  have hpre (q : R) := residual_active_prefix (hL := hL) q
  choose pre hlen hlang using hpre
  let encode : R → Set U := fun q => {u | reach (pre q) u}
  have hmem (q : R) (w : List A) :
      w ∈ q.val.val ↔ ∃ u ∈ encode q, suffix u w :=
    (hlang q w).trans (hunion _ (hlen q) w)
  have he : Function.Injective encode := by
    intro p q he
    apply Subtype.ext
    apply Subtype.ext
    ext w
    rw [hmem p,hmem q,he]
  simpa only [Fintype.card_set] using Fintype.card_le_of_injective encode he

end Width
