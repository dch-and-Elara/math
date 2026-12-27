import Tower.Matrices
import Tower.Rank
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

namespace Seven.Tower
open Seven.Tower.Matrix

/-- Elements of a primary group killed by doubling. -/
abbrev Two (A : Type) [AddCommGroup A] := {x : A // (2:ℕ) • x = 0}

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype (Two A)] [Fintype (Two B)]

/-- Cardinality form of the Kummer sequence for a finitely generated
point group of rank r with one independent rational 2-torsion point. -/
def KummerCount (A : Type) [AddCommGroup A] [Fintype (Two A)] (r count : ℕ) : Prop :=
  count = 2^(r+1) * Fintype.card (Two A)

lemma no_two_primary (small : Fintype.card (Two B) = 1)
    (primary : ∀ x : B, ∃ n : ℕ, (2^n : ℕ) • x = 0) : ∀ x : B, x = 0 := by
  have inj (x : B) (hx : (2:ℕ) • x = 0) : x = 0 :=
    congrArg Subtype.val (Fintype.card_le_one_iff.mp small.le
      (⟨x,hx⟩ : Two B) ⟨0,smul_zero _⟩)
  intro x
  obtain ⟨n,h⟩ := primary x
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_smul] at h
    exact ih (inj _ h)

theorem neighbor_step [Fintype A] (r d : ℕ)
    (ha : KummerCount A r (2^(d+1))) (hb : KummerCount B r 2)
    (primary : ∀ x : B, ∃ n : ℕ, (2^n : ℕ) • x = 0)
    (f : A →+ B) (g : B →+ A) (dual : ∀ x, g (f x) = (2:ℕ) • x) :
    r = 0 ∧ (∀ x : B, x = 0) ∧ (∀ x : A, x+x = 0) ∧ Fintype.card A = 2^d := by
  have hn : Nonempty (Two B) := ⟨⟨0,smul_zero _⟩⟩
  have hp := Fintype.card_pos_iff.mpr hn
  unfold KummerCount at hb ha
  have hr : r = 0 := by
    cases r with
    | zero => rfl
    | succ r =>
      rw [pow_succ,pow_succ] at hb
      have h : 0 < (2:ℕ)^r := by positivity
      nlinarith
  subst r
  have hB := no_two_primary (B:=B) (by norm_num at hb; omega) primary
  have hA (x : A) : (2:ℕ) • x = 0 := by rw [← dual,hB (f x),map_zero]
  let e : A ≃ Two A := ⟨fun x => ⟨x,hA x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  refine ⟨rfl,hB,fun x => by simpa [two_smul] using hA x, ?_⟩
  rw [Fintype.card_congr e]
  rw [pow_succ] at ha
  norm_num at ha
  omega

/-- Select one of the four measured twists containing the first prime pair. -/
def packetColumns (u v : Bool) : List ℕ × List ℕ × ℕ :=
  if u then (if v then (J8,B8,4) else (J6,B6,4))
  else (if v then (J7,B7,4) else (J5,B5,2))

lemma packet_counts (u v : Bool) :
    ways (packetColumns u v).1 0 = 2^((packetColumns u v).2.2 + 1) ∧
    ways (packetColumns u v).2.1 0 = 2 := by
  cases u <;> cases v
  · exact ⟨J5_solutions,B5_solutions⟩
  · exact ⟨J7_solutions,B7_solutions⟩
  · exact ⟨J6_solutions,B6_solutions⟩
  · exact ⟨J8_solutions,B8_solutions⟩

/-- The input connecting the concrete descent matrices to Kummer counts
is an arithmetic obligation. No assumption on either primary exponent. -/
theorem first_pair_step [Fintype A] (r : ℕ) (u v : Bool)
    (ha : KummerCount A r (ways (packetColumns u v).1 0))
    (hb : KummerCount B r (ways (packetColumns u v).2.1 0))
    (primary : ∀ x : B, ∃ n : ℕ, (2^n : ℕ) • x = 0)
    (f : A →+ B) (g : B →+ A) (dual : ∀ x, g (f x) = (2:ℕ) • x) :
    r = 0 ∧ (∀ x : B, x = 0) ∧ (∀ x : A, x+x = 0) ∧
      Fintype.card A = 2^((packetColumns u v).2.2) := by
  rw [(packet_counts u v).1] at ha
  rw [(packet_counts u v).2] at hb
  exact neighbor_step r _ ha hb primary f g dual

#print axioms first_pair_step
end Seven.Tower
