import Tower.RationalRank
import Descent.Archive

namespace Seven.Tower.Primes.Data
open Seven.Characters Seven.Descent

def baseRun (u v : Bool) :=
  if u then (if v then Archive.B3 else Archive.B1) else (if v then Archive.B2 else Archive.B0)
def pairRun (u v : Bool) :=
  if u then (if v then Archive.B8 else Archive.B6) else (if v then Archive.B7 else Archive.B5)

theorem archive_columns (u v : Bool) :
    (baseRun u v).columns = initial u v ∧
    (pairRun u v).columns = (packetColumns u v).2.1 := by
  cases u <;> cases v
  · exact ⟨Archive.B0_matrix,Archive.B5_matrix⟩
  · exact ⟨Archive.B2_matrix,Archive.B7_matrix⟩
  · exact ⟨Archive.B1_matrix,Archive.B6_matrix⟩
  · exact ⟨Archive.B3_matrix,Archive.B8_matrix⟩

theorem archive_parameters (u v : Bool) :
    (baseRun u v).twist = (if u then -79 else 1) * (if v then -1617299 else 1) ∧
    (pairRun u v).twist = (baseRun u v).twist * 941257 := by
  cases u <;> cases v <;> decide +kernel

def pairs {m : ℕ} (a : Cube (m+2)) : Finset (Fin m) :=
  Finset.univ.filter fun i => a i.succ.succ = 1

variable (F : Data)

/-- Identify the arithmetic parameter of every character, with no
ordering assumption on the selected subset of prime pairs. -/
theorem twist_decomposition {m : ℕ} (a : Cube (m+2)) :
    F.twist a = ((baseRun (firstBit a) (secondBit a)).twist : ℚ) *
      ∏ i ∈ pairs a, ((F.P i : ℚ) * F.Q i) ∧ pairCount a = (pairs a).card := by
  refine ⟨?_,rfl⟩
  rw [(archive_parameters _ _).1,twist,Fin.prod_univ_succ,Fin.prod_univ_succ,
    pairs,Finset.prod_filter,← mul_assoc]
  congr 1
  · simp only [firstBit,secondBit,decide_eq_true_eq,Fin.succ_zero_eq_one]
    split_ifs <;> norm_num [radicand] <;> assumption

theorem twist_empty {m : ℕ} (a : Cube (m+2)) (h : pairCount a = 0) :
    F.twist a = (baseRun (firstBit a) (secondBit a)).twist := by
  have he : pairs a = ∅ := Finset.card_eq_zero.mp h
  rw [(F.twist_decomposition a).1, he,Finset.prod_empty,mul_one]

theorem twist_first_pair (a : Cube 3) (h : pairCount (m:=1) a = 1) :
    F.twist a = (pairRun (firstBit (m:=1) a) (secondBit (m:=1) a)).twist := by
  have he : pairs (m:=1) a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact h)
  rw [(F.twist_decomposition (m:=1) a).1,he,Fin.prod_univ_one,(archive_parameters _ _).2,
    Int.cast_mul,Int.cast_ofNat]
  norm_num [P,Q]

#print axioms archive_columns
#print axioms twist_decomposition
#print axioms twist_first_pair
end Seven.Tower.Primes.Data
