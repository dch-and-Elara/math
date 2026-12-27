import Common.Small
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Pi

namespace Journal.Forests.Small.Count
open LabelledGraph

abbrev Row := LabelledGraph (Fin 8) (Fin 13)
abbrev Col := Fin 13 → Bool
abbrev Cut := Fin 8 → Bool

def Same (R : Row) (p : Cut) (e : Fin 13) : Prop :=
  p (R.ends e).1 = p (R.ends e).2

def Fits (R : Row) (s : Fin 13 → Prop) (p : Cut) : Prop :=
  ∀ f, s f → Same R p f

theorem criterion (R : Row) (s : Fin 13 → Prop) :
    R.Forest s ↔ ∀ e, s e → ∃ p, ¬Same R p e ∧ ∀ f, s f → f ≠ e → Same R p f := by
  classical
  rw [forest_iff_cuts]
  constructor
  · intro h e he
    obtain ⟨p,hp,hq,hf⟩ := h e he
    exact ⟨fun u => decide (p u),by simp [Same,hp,hq],
      fun f hs hne => by simp [Same,hf f hs hne]⟩
  · intro h e he
    obtain ⟨p,hp,hf⟩ := h e he
    exact ⟨fun v => p v = p (R.ends e).1,rfl,Ne.symm hp,fun f hs hne => by
      dsimp only
      rw [show p (R.ends f).1 = p (R.ends f).2 from hf _ hs hne]⟩

lemma xor_same (R : Row) (p q : Cut) (e : Fin 13) :
    Same R (fun v => p v ^^ q v) e ↔ (Same R p e ↔ Same R q e) := by
  unfold Same
  dsimp only
  cases p (R.ends e).1 <;> cases p (R.ends e).2 <;>
    cases q (R.ends e).1 <;> cases q (R.ends e).2 <;> decide

theorem add_edge (R : Row) (s : Fin 13 → Prop) (e : Fin 13) (hn : ¬ s e)
    (hs : R.Forest s) :
    R.Forest (fun f => f = e ∨ s f) ↔ ∃ q, ¬Same R q e ∧ Fits R s q := by
  constructor
  · intro h
    obtain ⟨q,hq,hf⟩ := (criterion _ _).mp h e (.inl rfl)
    exact ⟨q,hq,fun f hf' => hf f (.inr hf') (by rintro rfl; contradiction)⟩
  · rintro ⟨q,hq,hf⟩
    apply (criterion _ _).mpr
    rintro f (rfl|h)
    · exact ⟨q,hq,fun i hi ne => hf _ (hi.resolve_left ne)⟩
    obtain ⟨p,hp,hp'⟩ := (criterion _ _).mp hs f h
    by_cases he : Same R p e
    · exact ⟨p,hp,fun i hi ne => hi.elim (fun h' => h' ▸ he) (fun h' => hp' i h' ne)⟩
    refine ⟨fun v => p v ^^ q v,?_,?_⟩
    · rw [xor_same]
      exact fun h' => hp (h'.mpr (hf _ h))
    · rintro i (rfl|h') ne
      · exact (xor_same _ _ _ _).mpr (iff_of_false he hq)
      · exact (xor_same _ _ _ _).mpr (iff_of_true (hp' _ h' ne) (hf _ h'))

def encode (p : Cut) : Fin 256 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn p)).toNat,by
    simpa using (BitVec.ofBoolListLE (List.ofFn p)).isLt⟩

lemma decode (p : Cut) : bit (encode p).val = p := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn p)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp)]
  simp only [Option.getD_some,List.getElem_ofFn]

def Valid (R : Row) (s : Fin 13 → Prop) (a : ℕ) : Prop :=
  ∀ i, a.testBit i = true ↔ i < 256 ∧ Fits R s (bit i)

def Table (R : Row) (t : ℕ → ℕ) : Prop :=
  ∀ (e : Fin 13) (i : Fin 256), (t e.val).testBit i.val = true ↔ Same R (bit i.val) e

variable {R : Row} {s : Fin 13 → Prop} {a : ℕ} {t : ℕ → ℕ}
lemma valid_next (h : Valid R s a) (ht : Table R t) (e : Fin 13) :
    Valid R (fun f => f = e ∨ s f) (a &&& t e.val) := by
  intro i
  rw [Nat.testBit_and,Bool.and_eq_true,h i]
  by_cases hi : i < 256
  · rw [ht e ⟨i,hi⟩]
    simp [hi,Fits,or_imp,forall_and]
    tauto
  · simp [hi]

lemma can_add (h : Valid R s a) (ht : Table R t) (e : Fin 13) :
    (a &&& t e.val) ≠ a ↔ ∃ q, ¬Same R q e ∧ Fits R s q := by
  constructor
  · intro he
    by_contra hc
    apply he
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : a.testBit i with
    | false => simp
    | true =>
      obtain ⟨hlt,hf⟩ := (h _).mp hi
      have hh : Same R (bit i) e := Classical.byContradiction fun hn => hc ⟨_,hn,hf⟩
      rw [Bool.true_and]
      exact (ht e ⟨i,hlt⟩).mpr hh
  · rintro ⟨q,hq,hf⟩ he
    have h' := (h (encode q).val).mpr ⟨(encode q).isLt,by rwa [decode]⟩
    have he' := congrArg (fun n : ℕ => n.testBit (encode q).val) he
    simp only [Nat.testBit_and,h',Bool.true_and] at he'
    have hsame := (ht e (encode q)).mp he'
    rw [decode] at hsame
    exact hq hsame

end Journal.Forests.Small.Count
