import Tower.ArithmeticFrob
import Tower.NormCycle

namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data
noncomputable section
variable {N : IntermediateField ℚ L} {p : ℕ} {P : Ideal O} {g : Aut}

/-- Arithmetic Frobenius on the square root of a rational integer,
with the sign read in the ground residue field. -/
theorem negative_iff {m : ℕ} (pos : 0 < m) (lt : m < p) (hp : p.Prime)
    (odd : 2 < p) (h : AtPrime N p P g) {r : O} (mem : r.val ∈ N) (sq : r^2 = (m:O)) :
    (m:ZMod p)^((p-1)/2) = -1 ↔ g r.val = -r.val := by
  have : P.IsPrime := h.1
  let ρ := Ideal.Quotient.mk P
  have nz {k : ℕ} (hk : 0 < k) (lk : k < p) : ρ (k:O) ≠ 0 := by
    intro he
    have a := Ideal.Quotient.eq_zero_iff_mem.mp he
    have d := (prime_int hp h.1 h.2.1 k).mp (by simpa using a)
    have := Int.le_of_dvd (by omega : 0 < (k:ℤ)) d
    omega
  have n2 : (2 : O ⧸ P) ≠ 0 := by simpa [map_ofNat] using nz (by decide : 0 < 2) odd
  have nr : ρ r ≠ 0 := by
    intro e
    apply nz pos lt
    rw [← sq,map_pow,e,zero_pow (by decide : 2 ≠ 0)]
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : CharP (O ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by rw [← map_natCast ρ];exact Ideal.Quotient.eq_zero_iff_mem.mpr h.2.1)
  let j := ZMod.castHom (dvd_refl p) (O ⧸ P)
  have e : ρ (act g r) = (m:O ⧸ P)^((p-1)/2) * ρ r := by
    have eq : 2*((p-1)/2)+1 = p := by obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega);omega
    rw [← map_natCast ρ,← sq,map_pow,← pow_mul,← pow_succ,eq]
    exact h.2.2 r _ mem rfl
  rw [← j.injective.eq_iff,map_pow,map_natCast,map_neg,map_one,
    ← mul_left_inj' nr,← e,show (-1:O ⧸ P) * ρ r = -ρ r by ring]
  have s : (g r.val)^2 = r.val^2 := by
    have a : r.val^2 = (m:L) := congrArg Subtype.val sq
    rw [← map_pow,a,map_natCast]
  constructor
  · intro he
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ s with hg|hg
    · rw [show act g r = r from Subtype.ext hg] at he
      exact (mul_ne_zero n2 nr (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact he.symm)).elim
    · exact hg
  · intro hg
    rw [show act g r = -r from Subtype.ext hg,map_neg]

namespace Fixed
variable (T : Fixed N)
lemma large {p : ℕ} (h : T.good p) : 33 < p := by
  have := h.2.1
  omega

theorem signs (s33 : ∃ r : O, r.val ∈ N ∧ r^2 = 33) {p : ℕ} (h : T.good p) :
    Norm.Signs p := by
  have bound := T.large h
  obtain ⟨P,b⟩ := h.2.2
  obtain ⟨Q,a⟩ := T.atSeed (side p)
  have init : Norm.Signs (seed (side p)) := by
    cases side p
    · exact Norm.seed_signs.1
    · exact Norm.seed_signs.2
  have k := init.2.1
  have three : value T.incl s ^ 2 = ((3:ℕ):O) := by
    apply Subtype.ext
    change T.incl Seven.Descent.FirstPair.radical ^ 2 = ((3:ℕ):L)
    rw [← map_pow,radical_sq,map_ofNat]; norm_num
  have h3 := (negative_iff (by decide : 0 < 3) (by omega) h.1 (by omega) b
    (T.inside _) three).mpr (T.flip _)
  obtain ⟨r,mr,sq⟩ := s33
  have eq : r^2 = ((33:ℕ):O) := by simpa using sq
  have act := (negative_iff (by decide : 0 < 33) k (seed_prime _) (by omega) a mr eq).mp
    (by simpa using init.2.2.2)
  have h33 := (negative_iff (by decide : 0 < 33) bound h.1 (by omega) b mr eq).mpr act
  exact ⟨h.1.odd_of_ne_two (by omega),bound,by simpa using h3,by simpa using h33⟩

end Fixed
#print axioms Fixed.signs
end
end Seven.Tower.SignAction
