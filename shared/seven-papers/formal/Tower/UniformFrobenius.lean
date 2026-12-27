import Tower.FixedArithmetic
import Tower.UniformRational
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Seven.Tower.Uniform
open Seven.Tower.SignAction Seven.Tower.Primes.Data Seven.Tower.FixedField
noncomputable section

variable {N : IntermediateField ℚ L} {p m : ℕ} {P : Ideal SignAction.O} {σ : Aut}

/-- On prime-to-residue-characteristic roots of unity the residue map
preserves order. The geometric sum argument works for composite conductors. -/
lemma residue_primitive {z : SignAction.O} (hz : IsPrimitiveRoot z m)
    (hp : p.Prime) (hm : ¬p ∣ m) (hP : P.IsPrime) (overP : (p:SignAction.O) ∈ P) :
    IsPrimitiveRoot (Ideal.Quotient.mk P z) m := by
  let _ := hP
  let ρ := Ideal.Quotient.mk P
  refine ⟨by rw [← map_pow,hz.pow_eq_one,map_one],fun j hj => ?_⟩
  have lift : z^j = 1 := by
    by_contra notOne
    have eq : (z^j)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have sum : (∑ i ∈ Finset.range m, (z^j)^i) = 0 := by
      have e := geom_sum_mul (z^j) m
      rw [eq,sub_self] at e
      exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr notOne)
    have e := congrArg ρ sum
    simp only [map_sum,map_pow,map_zero] at e
    change ρ z ^ j = 1 at hj
    rw [hj] at e
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at e
    exact hm (Int.natCast_dvd_natCast.mp ((prime_int hp hP overP (m:ℤ)).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [Int.cast_natCast,map_natCast] using e))))
  exact hz.dvd_of_pow_eq_one j lift

lemma cyclotomic_action {z : SignAction.O} (hz : IsPrimitiveRoot z m)
    (hm : 0 < m) (hp : p.Prime) (coprime : ¬p ∣ m) (h : AtPrime N p P σ)
    (mem : z.val ∈ N) : act σ z = z^(p%m) := by
  let ρ := Ideal.Quotient.mk P
  let _ : NeZero m := ⟨hm.ne'⟩
  have hρ := residue_primitive hz hp coprime h.1 h.2.1
  have ha : act σ z ^ m = 1 := by
    apply Subtype.ext
    change σ z.val ^ m = 1
    rw [← map_pow,show z.val ^ m = 1 from congrArg Subtype.val hz.pow_eq_one,map_one]
  obtain ⟨k,hk,he⟩ := hz.eq_pow_of_pow_eq_one ha
  rw [← he]
  apply congrArg (fun n => z^n)
  apply hρ.pow_inj hk (Nat.mod_lt _ hm)
  have e : ρ z ^ (p%m) = ρ z ^ p := by rw [← IsPrimitiveRoot.iff_orderOf.mp hρ]; exact pow_mod_orderOf _ _
  rw [← map_pow,he,e]
  exact h.2.2 z _ mem rfl

theorem Fixed.conductor_residue (T : Fixed N) {p : ℕ} (hp : T.good p)
    {z : SignAction.O} (hz : IsPrimitiveRoot z modulus) (mem : z.val ∈ N) :
    p % modulus = seed (side p) % modulus := by
  obtain ⟨P,hP⟩ := hp.2.2
  obtain ⟨Q,hQ⟩ := T.atSeed (side p)
  have hq := T.seed_good (side p)
  apply hz.pow_inj (Nat.mod_lt _ modulus_pos) (Nat.mod_lt _ modulus_pos)
  exact (cyclotomic_action hz modulus_pos hp.1 (prime_not_dvd_modulus hp.1 hp.2.1) hP mem).symm.trans
    (cyclotomic_action hz modulus_pos hq.1 (prime_not_dvd_modulus hq.1 hq.2.1) hQ mem)

lemma mod_transport {p q m : ℕ} (h : p % modulus = q % modulus) (hd : m ∣ modulus) :
    p % m = q % m := by
  rw [← Nat.mod_mod_of_dvd p hd,← Nat.mod_mod_of_dvd q hd,h]

lemma class_eight {p : ℕ} {c : Bool} (h : p % modulus = seed c % modulus) :
    p % 8 = 5 :=
  (mod_transport h eight_dvd_modulus).trans (by cases c <;> decide)

/-- Quadratic reciprocity on the small prime in the numerator. The
sign is fixed by the residue class modulo four. -/
lemma legendre_small {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp : p%4 = 1) (hq : q%4 = 1) (hr : r ≠ 2) (h : p%r = q%r) :
    legendreSym p (r:ℤ) = legendreSym q (r:ℤ) := by
  calc
    _ = legendreSym r (p:ℤ) := (legendreSym.quadratic_reciprocity_one_mod_four (q:=r) hp hr).symm
    _ = legendreSym r (q:ℤ) := by
      rw [legendreSym.mod r (p:ℤ),legendreSym.mod r (q:ℤ)]
      exact congrArg (fun n : ℕ => legendreSym r (n:ℤ)) h
    _ = _ := legendreSym.quadratic_reciprocity_one_mod_four (q:=r) hq hr

theorem five_symbols {p : ℕ} [Fact p.Prime] {c : Bool}
    (h : p % modulus = seed c % modulus) :
    legendreSym p (-1) = 1 ∧ legendreSym p 2 = -1 ∧ legendreSym p 3 = -1 ∧
    legendreSym p 11 = 1 ∧ legendreSym p 71 = 1 := by
  let q := seed c
  let _ : Fact q.Prime := ⟨Fixed.seed_prime c⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have h8 := class_eight h
  have p4 : p%4 = 1 := by omega
  have q4 : q%4 = 1 := by cases c <;> decide
  have p2 : p ≠ 2 := by omega
  have h3 : legendreSym q 3 = -1 := by cases c <;> decide +kernel
  have h11 : legendreSym q 11 = 1 := by cases c <;> decide +kernel
  have h71 : legendreSym q 71 = 1 := by cases c <;> decide +kernel
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [legendreSym.at_neg_one p2,ZMod.χ₄_nat_one_mod_four p4]
  · rw [legendreSym.at_two p2,ZMod.χ₈_nat_mod_eight,h8]
    decide
  · exact (legendre_small p4 q4 (by decide : 3 ≠ 2) (mod_transport h (by decide))).trans h3
  · exact (legendre_small p4 q4 (by decide : 11 ≠ 2) (mod_transport h (by decide))).trans h11
  · exact (legendre_small p4 q4 (by decide : 71 ≠ 2) (mod_transport h (by decide))).trans h71

#print axioms Fixed.conductor_residue
#print axioms five_symbols
end
end Seven.Tower.Uniform
