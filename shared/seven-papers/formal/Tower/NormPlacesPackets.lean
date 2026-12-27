import Tower.NormPlacesArithmetic

namespace Seven.Tower.Norm
open Primes Seven.Tower.Uniform SignAction FixedField Finset
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {B : FieldInputs N}

/-- The cyclotomic restriction of the chosen Frobenius classes. It is
retained by `FullPrimeFamily`. -/
def ConductorMatches (F : PrimeFamily B) : Prop :=
  ∀ p, F.D.good p → p%modulus = seed (side p)%modulus

theorem ConductorMatches.pair {F : PrimeFamily B} (C : ConductorMatches F)
    (i q : ℕ) (div : q ∣ modulus) : (F.D.P i * F.D.Q i)%q = 941257%q := by
  have l : F.D.P i % q = seed (side (F.D.P i)) % q := mod_transport
    (C _ (F.D.ok (2*i)).1) div
  have r : F.D.Q i % q = seed (side (F.D.Q i)) % q := mod_transport
    (C _ (F.D.ok (2*i+1)).1) div
  have a : side (F.D.P i) = false := by
    rw [← F.side_eq]; exact (F.D.ok (2*i)).2.trans (Data.colorP i)
  have b : side (F.D.Q i) = true := by
    rw [← F.side_eq]; exact (F.D.ok (2*i+1)).2.trans (Data.colorQ i)
  rw [Nat.mul_mod (F.D.P i) (F.D.Q i),l,r,a,b]
  exact (Nat.mul_mod 797 1181 q).symm

theorem ConductorMatches.square_two {F : PrimeFamily B} (C : ConductorMatches F) (s : Finset ℕ) :
    IsSquare (integralPacket F.D s : @PadicInt 2 ⟨by decide⟩) := by
  apply packet_square_at_two
  intro i _
  have h := (ZMod.natCast_eq_natCast_iff' _ 941257 8).mpr (C.pair i 8 eight_dvd_modulus)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,h]
  decide

theorem ConductorMatches.square_odd {F : PrimeFamily B} (C : ConductorMatches F)
    (s : Finset ℕ) {p : ℕ} [Fact p.Prime] (old : p = 3 ∨ p = 11 ∨ p = 19 ∨ p = 71 ∨ p = 79) :
    IsSquare (integralPacket F.D s : ℤ_[p]) := by
  have hn : p ≠ 2 := by rcases old with h|h|h|h|h <;> omega
  have div : p ∣ modulus := by rcases old with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨r,hr,he⟩ : ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ (941257 : ℤ)-r^2 := by
    rcases old with rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨9,by decide,by decide⟩
    · exact ⟨29,by decide,by decide⟩
  apply packet_square_at_odd F.D hn s
  intro i _
  refine ⟨r,hr,?_⟩
  have e := (ZMod.natCast_eq_natCast_iff' _ 941257 p).mpr (C.pair i p div)
  have hs := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast at hs ⊢
  rw [Nat.cast_mul] at e
  rw [e]
  exact hs

end

section
open Seven.Descent Seven.Descent.Global
variable {D : Data}

def firstSeedParam (b : Bool) : ℤ := if b then -1617299 else 1

noncomputable def firstIntegral (D : Data) (s : Finset ℕ) (b : Bool) : ℤ :=
  firstSeedParam b * integralPacket D s

theorem firstIntegral_cast (s : Finset ℕ) (b : Bool) :
    (firstIntegral D s b : ℚ) = firstTwist D s b := by
  cases b <;> norm_num [firstIntegral,firstSeedParam,firstTwist,Data.radicand,integralPacket_cast,mul_comm]

theorem first_seed_ne (b : Bool) : firstSeedParam b ≠ 0 := by cases b <;> decide

theorem first_seed_unit {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) (h85 : p ≠ 85121) (b : Bool) :
    ¬ (p : ℤ) ∣ firstSeedParam b := by
  cases b
  · change ¬(p : ℤ) ∣ ((1 : ℕ) : ℤ)
    rw [Int.natCast_dvd_natCast]
    exact hp.not_dvd_one
  · have hi := Nat.prime_iff_prime_int.mp hp
    have no {q : ℕ} (hq : q.Prime) (h : p ≠ q) : ¬ (p : ℤ) ∣ (q : ℤ) := by
      rw [Int.natCast_dvd_natCast,Nat.dvd_prime hq]
      exact not_or.mpr ⟨hp.ne_one,h⟩
    change ¬ (p : ℤ) ∣ -(19*85121)
    rw [Int.dvd_neg,hi.dvd_mul]
    exact not_or.mpr ⟨no (by decide : Nat.Prime 19) h19,no (by norm_num : Nat.Prime 85121) h85⟩

theorem first_unit {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (h19 : p ≠ 19) (h85 : p ≠ 85121)
    (out : p ∉ packetSupport D s) (b : Bool) : ¬ (p : ℤ) ∣ firstIntegral D s b := by
  rw [firstIntegral,(Nat.prime_iff_prime_int.mp hp).dvd_mul, Int.natCast_dvd_natCast]
  exact not_or.mpr ⟨first_seed_unit hp h19 h85 b,mt (packet_dvd hp).mp out⟩

theorem separable_unit {p : ℕ} [Fact p.Prime] (bad : p ∉ oldBad) {t : ℤ} (unit : ¬ (p : ℤ) ∣ t) :
    (monicQuintic .J (t : ZMod p)).Separable := by
  have hp : p.Prime := Fact.out
  apply (monic_good .J t hp ?_).2
  intro h
  have div {q : ℕ} (hq : q.Prime) (hq' : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp hq').resolve_left hp.ne_one
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact bad (div (by decide : Nat.Prime 2) h ▸ by simp [oldBad])
        · exact bad (div (by decide : Nat.Prime 3) h ▸ by simp [oldBad])
      · exact bad (div (by decide : Nat.Prime 11) h ▸ by simp [oldBad])
    · exact bad (div (by decide : Nat.Prime 71) h ▸ by simp [oldBad])
  · exact unit (Int.natCast_dvd.mpr h)

end
#print axioms ConductorMatches.square_two
#print axioms ConductorMatches.square_odd
#print axioms first_unit
#print axioms separable_unit
end Seven.Tower.Norm
