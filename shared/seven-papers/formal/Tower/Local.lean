import Std

/-! Two local squareclass equations and the reduction to a single prime pair.
Coordinates at a marked prime are ordered (marked, other). -/
namespace Seven.Tower

abbrev Column := Bool × Bool

def rowTest (y₁ y₂ e x g l cross : Bool) : Prop :=
  ((y₁ ^^ (x && g)) ^^ cross, (y₂ ^^ (x && g)) ^^ cross) =
  (x && l, e ^^ (x && l))

/-- The two generating local classes have valuation bits 11, 10. Their unit
bits are 01 and ll. Eliminating the two local coefficients is reversible. -/
theorem two_local_rows (y₁ y₂ e x g l cross : Bool) :
    rowTest y₁ y₂ e x g l cross ↔
      e = (y₁ ^^ y₂) ∧ (y₁ ^^ (x && (g ^^ l)) ^^ cross) = false := by
  unfold rowTest
  cases y₁ <;> cases y₂ <;> cases e <;> cases x <;> cases g <;> cases l <;>
    cases cross <;> decide

def parity (f : Column → Bool) : List Column → Bool
  | [] => false
  | r :: rs => f r ^^ parity f rs

def rows (p q : Bool) (u : Bool) : List Column → Prop
  | [] => True
  | r :: rs =>
    (r.2 ^^ parity Prod.snd rs) = p ∧ (u ^^ r.1) = q ∧
    rows p q (u ^^ r.1) rs

theorem lastRow {p q u : Bool} {l : List Column} (h : rows p q u l)
    (hne : l ≠ []) : (u ^^ parity Prod.fst l) = q := by
  induction l generalizing u with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨_,h₂,hr⟩ := h
    rw [parity, ← Bool.xor_assoc]
    by_cases e : rs = []
    · simpa [e,parity] using h₂
    · exact ih hr e

theorem zeroRows {l : List Column} (h : rows false false false l)
    (hs : parity Prod.snd l = false) : ∀ r ∈ l, r = (false, false) := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨h₁,h₂,hr⟩ := h
    have h₃ : parity Prod.snd rs = false := by
      cases rs with
      | nil => rfl
      | cons s ss => exact hr.1
    have he : r = (false,false) := by
      rw [h₃] at h₁
      exact Prod.ext (by simpa using h₂) (by simpa using h₁)
    rw [h₂] at hr
    exact fun z hz => (List.mem_cons.mp hz).elim (fun e => e.trans he) (ih hr h₃ z)

/-- Arbitrary old tests. Only the actual one-pair kernel is used here.
No assumption on the kernel for sets of length two or more is made. -/
theorem onePair_suffices {Y : Type} (old : Y → Bool → Bool → Prop)
    (p q : Y → Bool) (branch : Y → Prop)
    (seed : ∀ y u v, old y u v → v = p y → u = q y →
      branch y ∧ u = false ∧ v = false)
    (y : Y) (l : List Column) (hne : l ≠ [])
    (ok : old y (parity Prod.fst l) (parity Prod.snd l))
    (h : rows (p y) (q y) false l) : branch y ∧ ∀ r ∈ l, r = (false,false) := by
  have hp : parity Prod.snd l = p y := by
    cases l with
    | nil => contradiction
    | cons r rs => exact h.1
  have hq : parity Prod.fst l = q y := by simpa using lastRow h hne
  obtain ⟨hb,hu,hv⟩ := seed y _ _ ok hp hq
  rw [← hp, ← hq, hu, hv] at h
  exact ⟨hb,zeroRows h hv⟩

def diagSolutions (a b : Bool) : List Column :=
  [(false,false),(false,true),(true,false),(true,true)].filter
    fun v => !(v.1 && a) && !(v.2 && b)

theorem diagEven (a b : Bool) :
    ((diagSolutions a b).length = 1 ∨ (diagSolutions a b).length = 4) ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The two-step zero-edge argument transfers the diagonal bit of a seed. -/
theorem propagate {α : Type} (edge : α → α → Bool) (diag : α → Bool)
    (extend : ∀ p q, ∃ w, w ≠ p ∧ w ≠ q ∧ edge p w = false ∧ edge q w = false)
    (evenNullity : ∀ v w, w ≠ v → edge v w = false →
      (diagSolutions (diag v) (diag w)).length = 1 ∨
      (diagSolutions (diag v) (diag w)).length = 4)
    (seed : α) (hs : diag seed = false) : ∀ v, diag v = false := by
  intro v
  obtain ⟨w,hv,hq,hvw,hqw⟩ := extend v seed
  exact ((diagEven _ _).mp (evenNullity v w hv hvw)).trans
    (((diagEven _ _).mp (evenNullity seed w hq hqw)).symm.trans hs)

#print axioms two_local_rows
#print axioms onePair_suffices
#print axioms propagate
end Seven.Tower
