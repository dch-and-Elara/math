import Tower.Twists
import Tower.Packets
import Tower.TransferSeed

namespace Seven.Tower.Primes.Data
open Seven.Characters Seven.Tower.Matrix Seven.Tower.Packets

def initial (u v : Bool) := if u then (if v then B3 else B1) else (if v then B2 else B0)

/-- The group on the neighbour is used with the rank of its rationally
isogenous partner. The input specifies the descent and a detected entry
only at the three old nontrivial twists. -/
def DescentAt (u v : Bool) (j r : ℕ) : Prop :=
  ∃ (B : Type) (_ : AddCommGroup B) (_ : Fintype (Two B)),
  if j = 0 then
    KummerCount B r (ways (initial u v) 0) ∧
    (u = true ∨ v = true →
      (∀ b : B, ∃ k : ℕ, (2^k : ℕ) • b = 0) ∧
      ∃ (P : Type) (_ : AddCommGroup P), Nonempty (Plane.Cross B P))
  else
    ∃ (Y : Type) (old : Y → Bool → Bool → Prop) (p q : Y → Bool) (w : Bool → Y),
    Nat.card (BBase old p q) = ways (packetColumns u v).2.1 0 ∧
    Function.Injective w ∧ (∀ i, old (w i) false false ∧ p (w i) = false ∧ q (w i) = false) ∧
    KummerCount B r (Nat.card (BRows old p q (j-1)))

lemma count_two {B : Type} [AddCommGroup B] [Fintype (Two B)] {r : ℕ}
    (h : KummerCount B r 2) : r = 0 := by
  have hn : Nonempty (Two B) := ⟨⟨0,smul_zero _⟩⟩
  have hp := Fintype.card_pos_iff.mpr hn
  unfold KummerCount at h
  cases r with
  | zero => rfl
  | succ r =>
    rw [pow_succ,pow_succ] at h
    have h' : 0 < (2:ℕ)^r := by positivity
    nlinarith

theorem rank_from_descent {u v : Bool} {j r : ℕ} (cert : DescentAt u v j r) : r = 0 := by
  obtain ⟨B,inst,ft,h⟩ := cert
  split at h
  · obtain ⟨ha,hb⟩ := h
    by_cases ne : u = true ∨ v = true
    · obtain ⟨primary,P,grp,⟨C⟩⟩ := hb ne
      have he : ways (initial u v) 0 = 8 := by
        cases u <;> cases v <;> simp [initial,B1_solutions,B2_solutions,B3_solutions] at ne ⊢
      rw [he] at ha
      exact (C.neighbor ha primary).1
    · simp at ne
      rw [ne.1, ne.2] at ha
      change KummerCount B r (ways B0 0) at ha
      rw [B0_solutions] at ha
      exact count_two ha
  · obtain ⟨Y,old,p,q,w,seed,inj,hw,hb⟩ := h
    have h0 := seed.trans (packet_counts u v).2
    rw [Nat.card_congr (reduceB old p q (j-1) (zero_seed old p q h0 w inj hw)),h0] at hb
    exact count_two hb

def firstBit {m : ℕ} (a : Cube (m+2)) := decide (a 0 = 1)
def secondBit {m : ℕ} (a : Cube (m+2)) := decide (a 1 = 1)
def pairCount {m : ℕ} (a : Cube (m+2)) :=
  (Finset.univ.filter fun i : Fin m => a ⟨i.val+2,by omega⟩ = 1).card

theorem rational_zero {m : ℕ} (a : Cube (m+2)) (X : Type) [AddCommGroup X] [Module.Finite ℤ X]
    (cert : DescentAt (firstBit a) (secondBit a) (pairCount a) (Module.finrank ℤ X)) :
    Module.rank ℤ X = 0 :=
  (Module.rank_eq_zero_iff_isTorsion (R:=ℤ)).mpr
    ((Module.finrank_eq_zero_iff_isTorsion (R:=ℤ)).mp (rank_from_descent cert))

#print axioms rank_from_descent
#print axioms rational_zero
end Seven.Tower.Primes.Data
