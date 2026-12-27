import Tower.SeedEuler
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data Seven.Descent.FirstPair NumberField
noncomputable section
local notation "d" => Seven.Descent.FirstPair.radical

variable {N : IntermediateField ℚ L} {p q m : ℕ} {P : Ideal O} {σ : Aut}

lemma cyclotomic [Fact m.Prime] {z : O} (hz : IsPrimitiveRoot z m)
    (hp : p.Prime) (ne : m ≠ p) (h : AtPrime N p P σ)
    (mem : z.val ∈ N) : act σ z = z^(p%m) := by
  have hm : m.Prime := Fact.out
  have : P.IsPrime := h.1
  let ρ := Ideal.Quotient.mk P
  have hρ : IsPrimitiveRoot (ρ z) m := by
    rw [IsPrimitiveRoot.iff_orderOf,orderOf_eq_prime_iff]
    refine ⟨by rw [← map_pow,hz.pow_eq_one,map_one],?_⟩
    intro h1
    have e := congrArg ρ (hz.geom_sum_eq_zero hm.one_lt)
    simp only [map_sum,map_pow,h1,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at e
    exact nonzero hp h.1 h.2.1 hm ne (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_natCast];exact e))
  have ha : act σ z ^ m = 1 := by
    apply Subtype.ext
    change σ z.val ^ m = 1
    rw [← map_pow,show z.val ^ m = 1 from congrArg Subtype.val hz.pow_eq_one,map_one]
  obtain ⟨k,hk,he⟩ := hz.eq_pow_of_pow_eq_one ha
  rw [← he]
  apply congrArg (fun n => z^n)
  apply hρ.pow_inj hk (Nat.mod_lt _ hm.pos)
  have e : ρ z ^ (p%m) = ρ z ^ p := by rw [← IsPrimitiveRoot.iff_orderOf.mp hρ]; exact pow_mod_orderOf _ _
  rw [← map_pow,he,e]
  exact h.2.2 z _ mem rfl

def seed (c : Bool) : ℕ := if c then 1181 else 797
def side (p : ℕ) : Bool := decide (p%19 = 3)

structure Fixed (N : IntermediateField ℚ L) where
  incl : K →ₐ[ℚ] L
  inside : ∀ x, incl x ∈ N
  frob : Bool → Aut
  atSeed : ∀ c, ∃ P, AtPrime N (seed c) P (frob c)
  flip : ∀ c, frob c (incl d) = -incl d
  invol : ∀ c x, frob c (frob c (incl x)) = incl x
  root19 : ∃ z : O, IsPrimitiveRoot z 19 ∧ z.val ∈ N

namespace Fixed
variable (T : Fixed N)
def good (p : ℕ) : Prop := Nat.Prime p ∧ (p = 797 ∨ p = 1181 ∨ 85121 < p) ∧
    ∃ P, AtPrime N p P (T.frob (side p))

lemma seed_prime (c : Bool) : (seed c).Prime := by
  cases c
  · exact primeP.out
  · exact primeQ.out

lemma seed_side (c : Bool) : side (seed c) = c := by cases c <;> decide

lemma seed_good (c : Bool) : T.good (seed c) := by
  unfold good
  rw [seed_side]
  exact ⟨seed_prime c,by cases c <;> decide,T.atSeed c⟩

lemma side_of_frob {c : Bool} (hp : p.Prime) (large : 85121 < p)
    (h : AtPrime N p P (T.frob c)) : side p = c := by
  obtain ⟨z,hz,mem⟩ := T.root19
  obtain ⟨Q,hq⟩ := T.atSeed c
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have a := cyclotomic hz hp (by omega) h mem
  have b := cyclotomic hz (seed_prime c) (by cases c <;> decide) hq mem
  have e := hz.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (a.symm.trans b)
  conv => rhs; rw [← seed_side c]
  unfold side
  rw [e]

end Fixed
#print axioms Fixed.side_of_frob
end
end Seven.Tower.SignAction
