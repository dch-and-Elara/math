import Tower.CharacterShape

namespace Seven.Tower.Norm
open Primes Primes.Data Seven.Characters Finset
noncomputable section
variable {m : ℕ}

def headChar (m : ℕ) (u v : Bit) : Cube (m+2) :=
  Fin.cases u (Fin.cases v (fun _ => 0))

def special (a : Cube (m+2)) := exceptional (selectedPairs a) (firstBit a) (secondBit a)

lemma headChar_special (u v : Bit) (h : u = 1 ∨ v = 1) : special (headChar m u v) := by
  constructor
  · simp [selectedPairs,pairs,headChar]
  · rw [Bool.or_eq_true,firstBit,secondBit,decide_eq_true_eq,decide_eq_true_eq,
      ← Fin.succ_zero_eq_one]
    simpa only [headChar,Fin.cases_succ,Fin.cases_zero]

theorem special_cases (a : Cube (m+2)) (h : special a) :
    a = headChar m 1 0 ∨ a = headChar m 0 1 ∨ a = headChar m 1 1 := by
  obtain ⟨hs,hb⟩ := h
  have ht (i : Fin m) : a i.succ.succ = 0 := by
    rcases bit_cases (a i.succ.succ) with e|e
    · exact e
    have hm : i.val ∈ selectedPairs a :=
      mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    simp [hs] at hm
  have eq : a = headChar m (a 0) (a 1) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [headChar,Fin.cases_succ,Fin.cases_zero,Fin.succ_zero_eq_one]
    simpa [headChar] using ht k
  simp only [firstBit,secondBit,Bool.or_eq_true,decide_eq_true_eq] at hb
  rw [eq]
  clear eq hs ht
  rcases bit_cases (a 0) with e|e <;> rcases bit_cases (a 1) with f|f <;>
    simp [e,f] at hb ⊢

theorem different :
    headChar m 1 0 ≠ headChar m 0 1 ∧ headChar m 1 0 ≠ headChar m 1 1 ∧
    headChar m 0 1 ≠ headChar m 1 1 := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · exact one_ne_zero (congrFun e 0)
  · exact zero_ne_one (by simpa only [headChar,Fin.cases_succ,Fin.cases_zero] using congrFun e (Fin.succ 0) : (0:Bit) = 1)
  · exact zero_ne_one (congrFun e 0)

variable {D : Data} {X : ℕ → ℚ → Type} [∀ n d, AddCommGroup (X n d)]
  (H : Inputs D X m)
include H

theorem Inputs.plane (u v : Bit) (h : u = 1 ∨ v = 1) :
    Nonempty (Height.Plane ≃+ X 0 (D.twist (headChar m u v))) :=
  (H.character D _).shape.1 (headChar_special u v h)

theorem Inputs.rest (a : Cube (m+2)) (h : ¬special a) (x : X 0 (D.twist a)) :
    (2:ℕ) • x = 0 := (H.character D _).shape.2 h x

end
#print axioms special_cases
#print axioms Inputs.plane
#print axioms Inputs.rest
end Seven.Tower.Norm
