import Elongation.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Seven.Elongation
open Journal.Blocks

variable {k n m t a b : ℕ}

def Fits (k t m d : ℕ) (ν : Counts → ℕ) (f : Fin t → Label k → Fin m) : Prop :=
  ∀ c, sumFin (fun i => ν (colourCounts (f i) c)) ≤ d

def Joint (k t a b m : ℕ) : Prop :=
  ∃ f, Fits k t m a gNullity f ∧ Fits k t m b hNullity f

def Only (k t d : ℕ) (ν : Counts → ℕ) (m : ℕ) : Prop := ∃ f, Fits k t m d ν f

def Opt (P : ℕ → Prop) (k : ℕ) : Prop := P k ∧ ∀ m, P m → k ≤ m

private def cat (n i : ℕ) (h : i < 3) : Fin (n+3) := ⟨i,by omega⟩

private def extraSpoke (r : Fin (n+3)) (j : Fin (n+1)) : Fin (n+3) :=
  Fin.cases r (fun j => ⟨j.val+3,by omega⟩) j

/-- A three-colouring of the six core labels, and one fresh colour on
each of the remaining n copies of the star. -/
def extra (n : ℕ) : Label (n+2) → Fin (n+3)
  | ⟨.e12,_⟩ => cat n 0 (by decide)
  | ⟨.e13,_⟩ => cat n 1 (by decide)
  | ⟨.e23,_⟩ => cat n 2 (by decide)
  | ⟨.e34,j⟩ => extraSpoke (cat n 2 (by decide)) j
  | ⟨.e24,j⟩ => extraSpoke (cat n 0 (by decide)) j
  | ⟨.e14,j⟩ => extraSpoke (cat n 1 (by decide)) j

private theorem tailCount (c : Fin (n+3)) :
    sumFin (fun j : Fin n => indicator c (⟨j.val+3,by omega⟩ : Fin (n+3))) =
    if 3 ≤ c.val then 1 else 0 := by
  split
  next h =>
    let i : Fin n := ⟨c.val-3, by omega⟩
    rw [← sumFin_indicator i]
    apply sumFin_congr
    intro j
    simp only [indicator,Fin.ext_iff,i]
    split <;> split <;> omega
  next h =>
    have hz (j : Fin n) : c ≠ (⟨j.val+3,by omega⟩ : Fin (n+3)) := by
      intro e
      have := congrArg Fin.val e
      dsimp at this
      omega
    simp [indicator,hz,sumFin_const]

private theorem extraCount (c r : Fin (n+3)) :
    sumFin (fun j : Fin (n+1) => indicator c (extraSpoke r j)) =
      indicator c r + (if 3 ≤ c.val then 1 else 0) := by
  rw [sumFin_succ]
  simp only [extraSpoke,Fin.cases_zero,Fin.cases_succ,tailCount]

private def shape3 (a b c d : ℕ) : Counts
  | .e12 => a
  | .e13 => b
  | .e23 => c
  | .e34 => c+d
  | .e24 => a+d
  | .e14 => b+d

private theorem threeShape (c : Fin (n+3)) :
    colourCounts (extra n) c =
    shape3 (if c.val = 0 then 1 else 0) (if c.val = 1 then 1 else 0)
      (if c.val = 2 then 1 else 0) (if 3 ≤ c.val then 1 else 0) := by
  funext e
  cases e
  · change sumFin (fun _ : Fin 1 => indicator c (cat n 0 (by decide))) = _
    simp only [sumFin_const,one_mul,indicator,shape3,cat,Fin.ext_iff]
  · change sumFin (fun _ : Fin 1 => indicator c (cat n 1 (by decide))) = _
    simp only [sumFin_const,one_mul,indicator,shape3,cat,Fin.ext_iff]
  · change sumFin (fun _ : Fin 1 => indicator c (cat n 2 (by decide))) = _
    simp only [sumFin_const,one_mul,indicator,shape3,cat,Fin.ext_iff]
  · change sumFin (fun j : Fin (n+1) => indicator c (extraSpoke (cat n 2 (by decide)) j)) = _
    rw [extraCount]; simp only [indicator,shape3,cat,Fin.ext_iff]
  · change sumFin (fun j : Fin (n+1) => indicator c (extraSpoke (cat n 0 (by decide)) j)) = _
    rw [extraCount]; simp only [indicator,shape3,cat,Fin.ext_iff]
  · change sumFin (fun j : Fin (n+1) => indicator c (extraSpoke (cat n 1 (by decide)) j)) = _
    rw [extraCount]; simp only [indicator,shape3,cat,Fin.ext_iff]

theorem freeExtra (c : Fin (n+3)) :
    gNullity (colourCounts (extra n) c) = 0 ∧
    hNullity (colourCounts (extra n) c) = 0 := by
  rw [threeShape]
  split_ifs <;> first | omega | decide

theorem joint_upper (hk : 2 ≤ k) : Joint k t a b (k+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨fun _ => extra n, fun c => by simp [(freeExtra c).1,sumFin_const],
        fun c => by simp [(freeExtra c).2,sumFin_const]⟩

theorem individual_upper (hk : 2 ≤ k) : Only k t a gNullity k ∧ Only k t b hNullity k := by
  cases k with
  | zero => omega
  | succ n =>
    let r : Fin (n+1) := ⟨0,by omega⟩
    let s : Fin (n+1) := ⟨1,by omega⟩
    have h : r ≠ s := by simp [r,s]
    exact ⟨⟨fun _ => paint r s, fun c => by simp [(typeII r s c h).1,sumFin_const]⟩,
      ⟨fun _ => paint r r, fun c => by simp [(typeI r c).2,sumFin_const]⟩⟩

theorem gcap (z : Counts) : size z ≤ 3 + gNullity z := by
  have h : gRank z ≤ 3 := (Support.ofCounts z).rank_le_three
  unfold gNullity; omega

theorem hcap (z : Counts) : size z ≤ 3 + hNullity z := by
  have h : hRank z ≤ 3 := by
    unfold hRank
    generalize decide (0 < matchingSize z .j1) = x
    generalize decide (0 < matchingSize z .j2) = y
    generalize decide (0 < matchingSize z .j3) = w
    cases x <;> cases y <;> cases w <;> decide
  unfold hNullity; omega

theorem individual_lower {ν : Counts → ℕ} (cap : ∀ z, size z ≤ 3 + ν z)
    (hk : 2 ≤ k) (ht : k*a < 3*t) (h : Only k t a ν m) : k ≤ m := by
  obtain ⟨f,hf⟩ := h
  have H : t*(k*3) ≤ m*(t*3+a) := by
    calc
      _ = sumFin (fun i => sumFin fun c => size (colourCounts (f i) c)) := by
        simp only [size_conservation hk,sumFin_const]
      _ = sumFin (fun c => sumFin fun i => size (colourCounts (f i) c)) := sumFin_swap _
      _ ≤ sumFin (fun _ : Fin m => t*3+a) := by
        apply sumFin_le
        intro c
        have he := sumFin_le (fun i => cap (colourCounts (f i) c))
        rw [sumFin_add,sumFin_const] at he
        exact he.trans (Nat.add_le_add_left (hf c) _)
      _ = _ := sumFin_const _ _
  by_contra hmk
  have le := Nat.mul_le_mul_right (t*3+a) (show m+1 ≤ k by omega)
  nlinarith

theorem integer_optima (hk : 2 ≤ k) (ht : k*a + k*b/2 < t) :
    Opt (Joint k t a b) (k+1) ∧ Opt (Only k t a gNullity) k ∧ Opt (Only k t b hNullity) k := by
  have hg := fun {m} (h : Only k t a gNullity m) =>
    individual_lower gcap hk (by omega) h
  have hh := fun {m} (h : Only k t b hNullity m) =>
    individual_lower hcap hk (by omega) h
  refine ⟨⟨joint_upper hk, ?_⟩, ⟨(individual_upper (a:=a) (b:=b) hk).1, fun _ => hg⟩,
    ⟨(individual_upper (a:=a) (b:=b) hk).2, fun _ => hh⟩⟩
  intro m hm
  have le : k ≤ m := by
    obtain ⟨f,hf,_⟩ := hm
    exact hg ⟨f,hf⟩
  rcases le.eq_or_lt with e | h
  · subst m
    exact False.elim (ht.not_ge ((threshold hk).mp hm))
  · exact h

#print axioms integer_optima
end Seven.Elongation
