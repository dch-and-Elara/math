import Tower.Degree
import Tower.Primes
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum.Prime

namespace Seven.Tower.Primes.Data
open Seven.Radicals Module
noncomputable section
variable (D : Data)

def radicand : ℕ → ℚ
  | 0 => -79
  | 1 => -19*85121
  | j+2 => (D.P j : ℚ) * D.Q j

lemma unit_at {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    padicValRat p (q:ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd
    (fun hd => (Nat.dvd_prime hq).mp hd |>.elim hp.ne_one h)]
  rfl

lemma v19 {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 19) (h' : p ≠ 85121) :
    padicValRat p (-19*85121) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e := unit_at hp (show Nat.Prime 19 by norm_num) h
  have f := unit_at hp (show Nat.Prime 85121 by norm_num) h'
  norm_num at e f
  rw [padicValRat.mul (by norm_num) (by norm_num),padicValRat.neg,e,f,add_zero]

lemma prP (j : ℕ) : Nat.Prime (D.P j) := D.prime _ (D.ok _).1
lemma prQ (j : ℕ) : Nat.Prime (D.Q j) := D.prime _ (D.ok _).1

lemma private_large (avoid : ¬ D.good 85121) (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, 797 ≤ p ∧ Nat.Prime p ∧ padicValRat p (D.radicand n) = 1 ∧
      ∀ i < n, padicValRat p (D.radicand i) = 0 := by
  have h79 : Nat.Prime 79 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  match n with
  | 0 => omega
  | 1 =>
    have ht : Nat.Prime 85121 := by norm_num
    refine ⟨85121,by decide,ht,?_,?_⟩
    · let _ : Fact (Nat.Prime 85121) := ⟨ht⟩
      have h := unit_at ht h19 (by decide)
      have e := padicValRat.self ht.one_lt
      norm_num at h e
      rw [radicand,padicValRat.mul (by norm_num) (by norm_num),padicValRat.neg,e,h,zero_add]
    · intro i hi
      have : i = 0 := by omega
      rw [this,radicand,padicValRat.neg]
      simpa using unit_at ht h79 (by decide)
  | j+2 =>
    let _ : Fact (D.P j).Prime := ⟨D.prP j⟩
    have h : 797 ≤ D.P j := by
      rw [← D.zero]; exact D.increasing.monotone (Nat.zero_le _)
    have he : D.P j ≠ 85121 := fun e => avoid (e ▸ (show D.good (D.P j) from (D.ok _).1))
    refine ⟨D.P j,h,D.prP j,?_,?_⟩
    · have ne : D.P j ≠ D.Q j := (D.increasing (show 2*j < 2*j+1 by omega)).ne
      rw [radicand,padicValRat.mul (Nat.cast_ne_zero.mpr (D.prP _).ne_zero)
        (Nat.cast_ne_zero.mpr (D.prQ _).ne_zero),padicValRat.self (D.prP j).one_lt,
        unit_at (D.prP j) (D.prQ j) ne,add_zero]
    · intro i hi
      match i with
      | 0 =>
        rw [radicand,padicValRat.neg]
        simpa using unit_at (D.prP j) h79 (by omega)
      | 1 => exact v19 (D.prP j) (by omega) he
      | k+2 =>
        have np : D.P j ≠ D.P k := (D.increasing (show 2*k < 2*j by omega)).ne'
        have nq : D.P j ≠ D.Q k := (D.increasing (show 2*k+1 < 2*j by omega)).ne'
        rw [radicand,padicValRat.mul (Nat.cast_ne_zero.mpr (D.prP _).ne_zero)
          (Nat.cast_ne_zero.mpr (D.prQ _).ne_zero),unit_at (D.prP j) (D.prP k) np,
          unit_at (D.prP j) (D.prQ k) nq,add_zero]

lemma private_places (avoid : ¬ D.good 85121) : Private D.radicand := by
  intro n
  cases n with
  | zero =>
    have h79 : Nat.Prime 79 := by norm_num
    refine ⟨79,h79,?_,fun i hi => by omega⟩
    rw [radicand,padicValRat.neg]
    simpa using padicValRat.self h79.one_lt
  | succ n =>
    obtain ⟨p,_,h,e,r⟩ := D.private_large avoid (n+1) (Nat.succ_pos _)
    exact ⟨p,h,e,r⟩

abbrev L := AlgebraicClosure ℚ
def radical (i : ℕ) : L := Classical.choose
  (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ L (D.radicand i)) (by decide : 0 < 2))
lemma sq_radical (i : ℕ) : D.radical i ^ 2 = algebraMap ℚ L (D.radicand i) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))

def K (n : ℕ) := level D.radical n
theorem tower (avoid : ¬ D.good 85121) :
    Monotone D.K ∧ (∀ n, finrank ℚ (D.K n) = 2^n) ∧
    (∀ n, D.radical n ∉ D.K n ∧ D.radical n ∈ D.K (n+1)) ∧
    D.radicand 0 = -79 ∧ D.radicand 1 = -1617299 ∧ D.radicand 2 = 941257 := by
  have h := D.private_places avoid
  refine ⟨chain _,degree _ _ h D.sq_radical,fun n =>
    ⟨odd_excludes _ _ h D.sq_radical (valuation _ _ h D.sq_radical n),mem_level _ (Nat.lt_succ_self n)⟩,
    rfl,?_,?_⟩
  · norm_num [radicand]
  · norm_num [radicand,P,Q]

end
#print axioms tower
end Seven.Tower.Primes.Data
