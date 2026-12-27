import GuardGrowth.Stationary
import Mathlib.Computability.DFA

namespace Width.GuardGrowth

open scoped Classical BigOperators Matrix

variable {A : Type*} {I : Type} [Fintype A] [Fintype I] {r : A → A → Prop}

def wordsOf (L : Language A) : Set (List A) := {w | w ∈ L}

abbrev EndState (M : DFA A I) := {t : I // t ∈ M.accept ∧ ∃ w, M.eval w = t}

abbrev Useful (M : DFA A I) (t : EndState M) :=
  {u : I // (∃ w, M.eval w = u) ∧ ∃ f, M.evalFrom u f = t.val}

namespace Useful

variable (M : DFA A I) (t : EndState M)

def src : Useful M t := ⟨M.start,⟨[],rfl⟩,t.property.2⟩
def dst : Useful M t := ⟨t.val,t.property.2,[],rfl⟩

noncomputable def moves : Template A (Useful M t) :=
  Finset.univ.filter (fun x => M.step x.1.val x.2.1 = x.2.2.val)

noncomputable abbrev machine := templateEdges (fun _ => moves M t)

theorem step (i : ℕ) (u v : Useful M t) (a : A) :
    machine M t i u a v ↔ M.step u.val a = v.val := by
  simp [machine,templateEdges,moves]

theorem reads (w : List A) (i : ℕ) (u v : Useful M t) :
    Reads (machine M t) i u w v ↔ M.evalFrom u.val w = v.val := by
  induction w generalizing i u with
  | nil => exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    constructor
    · rintro ⟨y,he,hY⟩
      rw [(step M t i u y a).mp he]
      exact (ih _ _).mp hY
    · intro h
      have hreach : ∃ p, M.eval p = M.step u.val a := by
        obtain ⟨p,hp⟩ := u.property.1
        exact ⟨p ++ [a],by rw [DFA.eval_append_singleton,hp]⟩
      have hprod : ∃ f, M.evalFrom (M.step u.val a) f = t.val := by
        obtain ⟨f,hf⟩ := v.property.2
        exact ⟨w ++ f,by rw [DFA.evalFrom_of_append,h,hf]⟩
      let y : Useful M t := ⟨M.step u.val a,hreach,hprod⟩
      exact ⟨y,(step M t i u y a).mpr rfl,(ih _ _).mpr h⟩

theorem deterministic {p q : Path A (Useful M t)} {i : ℕ} {u v : Useful M t}
    (hP : Walk (machine M t) i u p v) (hQ : Walk (machine M t) i u q v)
    (h : word p = word q) : p = q := by
  induction p generalizing i u q with
  | nil => cases q with
    | nil => rfl
    | cons => simp [word] at h
  | cons x p ih =>
    obtain ⟨a,y⟩ := x
    cases q with
    | nil => simp [word] at h
    | cons z q =>
      obtain ⟨b,w⟩ := z
      obtain ⟨rfl,hw⟩ := List.cons.inj (show a::word p = b::word q from h)
      have hyw : y = w := Subtype.ext (((step M t i u y a).mp hP.1).symm.trans
        ((step M t i u w a).mp hQ.1))
      subst w
      exact congrArg (List.cons (a,y)) (ih hP.2 hQ.2 hw)

theorem code (hI : IndependentLanguage r M.accepts) (n : ℕ) :
    Code r (machine M t) n (src M t) (dst M t) where
  unambiguous _ _ hP hQ h := deterministic M t hP hQ h
  independent _ _ hP hQ hc := by
    have hacc {p} (hp : Walk (machine M t) 0 (src M t) p (dst M t)) : word p ∈ M.accepts := by
      have he : M.eval (word p) = t.val := (reads M t (word p) 0 (src M t) (dst M t)).mp
        ((reads_iff_walk _).mpr ⟨p,rfl,hp⟩)
      exact M.mem_accepts.mpr (he.symm ▸ t.property.1)
    exact hI _ (hacc hP) _ (hacc hQ) hc

theorem positive {u v : Useful M t} (w : List A) (hw : M.evalFrom u.val w = v.val) :
    0 < (templateMatrix (moves M t) ^ w.length) v u := by
  have hR := (reads M t w 0 u v).mpr hw
  obtain ⟨p,hp,hP⟩ := (reads_iff_walk w).mp hR
  subst w
  rw [word_length]
  have he (n : ℕ) : matrixWord (fun _ => templateMatrix (moves M t)) n =
      templateMatrix (moves M t) ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [matrixWord,ih,pow_succ']
  have hblock : templateMatrix (moves M t) ^ p.length = block (machine M t) 0 p.length := by
    rw [← he,← templateWord_block]
    congr 1
    exact Subsingleton.elim _ _
  rw [hblock]
  exact Fintype.card_pos_iff.mpr
    (show Nonempty (Segment (machine M t) 0 p.length u v) from
      ⟨⟨p.get,by simpa only [List.ofFn_get] using hP⟩⟩)

theorem connected : ConnectedAt (templateMatrix (moves M t)) (src M t) (dst M t) := by
  constructor
  · intro u
    obtain ⟨p,hp⟩ := u.property.1
    exact ⟨p.length,positive M t p hp⟩
  · intro u
    obtain ⟨p,hp⟩ := u.property.2
    exact ⟨p.length,positive M t p hp⟩

theorem accepted (n : ℕ) (w : Fin n → A) :
    (∃ p : Segment (machine M t) 0 n (src M t) (dst M t), ∀ j, (p.val j).1 = w j) ↔
      M.eval (List.ofFn w) = t.val :=
  (reads_ofFn_iff_segment w).symm.trans (reads M t _ _ _ _)

theorem partition (n : ℕ) :
    Fintype.card (LanguageWord n (wordsOf M.accepts)) =
      ∑ q : EndState M, Fintype.card (AcceptedWord (machine M q) n (src M q) (dst M q)) := by
  let e : LanguageWord n (wordsOf M.accepts) ≃
      Σ q : EndState M, AcceptedWord (machine M q) n (src M q) (dst M q) :=
    { toFun := fun w =>
        let q : EndState M := ⟨M.eval (List.ofFn w.val),M.mem_accepts.mp w.property,_,rfl⟩
        ⟨q,w.val,(accepted M q n w.val).mpr rfl⟩
      invFun := fun x => ⟨x.2.val,M.mem_accepts.mpr (by
        rw [(accepted M x.1 n x.2.val).mp x.2.property]; exact x.1.property.1)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨q,⟨w,hw⟩⟩
        have he := (accepted M q n w).mp hw
        rcases q with ⟨q,prop⟩
        change M.eval (List.ofFn w) = q at he
        subst q
        rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]

#print axioms connected
#print axioms partition

end Useful
end Width.GuardGrowth
