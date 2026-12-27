import Descent.Projection
import Tower.Kummer
import Mathlib.GroupTheory.Coset.Card

namespace Seven.Descent

set_option linter.style.haveILetI false

open Seven.Tower.Matrix

/-- Evaluation of a selection of columns, with a fixed choice even for zero columns. -/
def evalColumns : (xs : List ℕ) → (Fin xs.length → Bool) → ℕ
  | [], _ => 0
  | x::xs, f => (if f 0 then x else 0) ^^^ evalColumns xs (fun i => f i.succ)

abbrev Solutions (xs : List ℕ) (target : ℕ) :=
  { f : Fin xs.length → Bool // evalColumns xs f = target }

instance (xs : List ℕ) (target : ℕ) : Fintype (Solutions xs target) :=
  inferInstanceAs (Fintype {f : Fin xs.length → Bool // evalColumns xs f = target})

theorem xor_translate_solution (a b t : ℕ) : a ^^^ b = t ↔ b = t ^^^ a := by
  constructor
  · intro h
    have h' := congrArg (· ^^^ a) h
    rwa [Nat.xor_comm a b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h'
  · rintro rfl
    rw [Nat.xor_comm t a, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

def splitSolutions (x : ℕ) (xs : List ℕ) (t : ℕ) :
    Solutions (x::xs) t ≃ Solutions xs t ⊕ Solutions xs (t ^^^ x) where
  toFun f :=
    if h : f.val 0 = true then
      Sum.inr ⟨fun i => f.val i.succ, by
        have hp := f.property
        change (if f.val 0 then x else 0) ^^^ _ = t at hp
        rw [h, ite_eq_left rfl, xor_translate_solution] at hp
        exact hp⟩
    else
      Sum.inl ⟨fun i => f.val i.succ, by
        have hf : f.val 0 = false := Bool.eq_false_iff.mpr h
        simpa [evalColumns, hf] using f.property⟩
  invFun f := match f with
    | Sum.inl g => ⟨Fin.cases false g.val, by simpa [evalColumns] using g.property⟩
    | Sum.inr g => ⟨Fin.cases true g.val, by
      simpa [evalColumns, xor_translate_solution] using g.property⟩
  left_inv f := by
    dsimp only
    by_cases hh : f.val 0 = true
    · simp only [dite_eq_left hh]
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hh.symm
      · rfl
    · simp only [dite_eq_right hh]
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (Bool.eq_false_iff.mpr hh).symm
      · rfl
  right_inv f := by
    cases f <;> simp

theorem card_solutions (xs : List ℕ) (t : ℕ) :
    Fintype.card (Solutions xs t) = ways xs t := by
  induction xs generalizing t with
  | nil =>
    by_cases h : t = 0
    · subst t
      let e : Solutions [] 0 ≃ (Fin 0 → Bool) :=
        ⟨Subtype.val, fun f => ⟨f,rfl⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr e]
      simp [ways]
    · haveI : IsEmpty (Solutions [] t) := ⟨fun f => h f.property.symm⟩
      simp [ways,h]
  | cons x xs ih =>
    rw [Fintype.card_congr (splitSolutions x xs t), Fintype.card_sum, ways, ih, ih]

theorem pack_eq_zero (xs : List ℕ) : pack xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack, Nat.add_eq_zero_iff, Nat.shiftLeft_eq, ih]

theorem pack_cons_xor {a b u v : ℕ} (ha : a < 256) (hb : b < 256) :
    (a ^^^ b) + ((u ^^^ v) <<< 8) = (a + (u <<< 8)) ^^^ (b + (v <<< 8)) := by
  have hc : a ^^^ b < 2^8 := Nat.xor_lt_two_pow ha hb
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [Nat.add_comm (a ^^^ b), Nat.add_comm a, Nat.add_comm b,
    Nat.mul_comm (u ^^^ v), Nat.mul_comm u, Nat.mul_comm v, Nat.testBit_xor,
    Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb]
  split <;> simp [Nat.testBit_xor, *]

/-- XOR evaluation with an explicit list of coefficient bits. -/
def evalList : List ℕ → List Bool → ℕ
  | x::xs, b::bs => (if b then x else 0) ^^^ evalList xs bs
  | _,_ => 0

theorem evalList_lt_byte {xs : List ℕ} (h : ∀ a ∈ xs, a < 256) (s : List Bool) :
    evalList xs s < 256 := by
  induction xs generalizing s with
  | nil => simp [evalList]
  | cons a xs ih =>
    cases s with
    | nil => simp [evalList]
    | cons b bs =>
      apply Nat.xor_lt_two_pow (n := 8)
      · cases b
        · simp
        · exact h a (by simp)
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) bs

private theorem pack_ofFn_xor {n : ℕ} (f g : Fin n → ℕ)
    (hf : ∀ i, f i < 256) (hg : ∀ i, g i < 256) :
    pack (List.ofFn fun i => f i ^^^ g i) = pack (List.ofFn f) ^^^ pack (List.ofFn g) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [List.ofFn_succ, pack]
    rw [ih _ _ (fun i => hf i.succ) (fun i => hg i.succ)]
    exact pack_cons_xor (hf 0) (hg 0)

private theorem pack_ofFn_zero (n : ℕ) : pack (List.ofFn (fun _ : Fin n => 0)) = 0 := by
  rw [pack_eq_zero]
  simp

private theorem pack_column (xs : List ℕ) {rows : ℕ} (h : xs.length = rows) :
    pack xs = pack (List.ofFn fun k : Fin rows => xs[k.val]?.getD 0) := by
  congr 1
  subst rows
  simp

theorem packed_eval (xs : List (List ℕ)) (rows : ℕ)
    (hlen : ∀ l ∈ xs, l.length = rows) (hbyte : ∀ l ∈ xs, ∀ n ∈ l, n < 256)
    (s : List Bool) :
    evalList (xs.map pack) s =
      pack (List.ofFn fun k : Fin rows => evalList (xs.map fun l => l[k.val]?.getD 0) s) := by
  induction xs generalizing s with
  | nil => simpa only [List.map_nil, evalList] using (pack_ofFn_zero rows).symm
  | cons l ls ih =>
    cases s with
    | nil => simpa only [evalList, List.map_cons] using (pack_ofFn_zero rows).symm
    | cons b bs =>
      simp only [List.map_cons, evalList]
      have ht := ih (fun z hz => hlen z (List.mem_cons_of_mem _ hz))
        (fun z hz => hbyte z (List.mem_cons_of_mem _ hz)) bs
      rw [ht]
      cases b with
      | false => simp
      | true =>
        simp only [ite_true]
        rw [pack_column l (hlen l (by simp))]
        symm
        apply pack_ofFn_xor
        · intro k
          have hk : k.val < l.length := by rw [hlen l (by simp)]; exact k.isLt
          simpa [List.getElem?_eq_getElem hk] using hbyte l (by simp) _ (List.getElem_mem hk)
        · intro k
          apply evalList_lt_byte
          intro n hn
          obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hn
          have hk : k.val < L.length := by rw [hlen L (by simp [hL])]; exact k.isLt
          simpa [List.getElem?_eq_getElem hk] using hbyte L (by simp [hL]) _ (List.getElem_mem hk)

/-- Exactly the vectors vanishing in every local byte quotient survive the packed matrix. -/
theorem packed_search_zero (xs : List (List ℕ)) (rows : ℕ)
    (hlen : ∀ l ∈ xs, l.length = rows) (hbyte : ∀ l ∈ xs, ∀ n ∈ l, n < 256)
    (s : List Bool) :
    evalList (xs.map pack) s = 0 ↔
      ∀ k : Fin rows, evalList (xs.map fun l => l[k.val]?.getD 0) s = 0 := by
  rw [packed_eval _ _ hlen hbyte, pack_eq_zero]
  simp

end Seven.Descent

