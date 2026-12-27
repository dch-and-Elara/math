import Tower.Reciprocal
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data NumberField IsDedekindDomain
noncomputable section
variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N]
local instance : NumberField N := NumberField.of_module_finite ℚ N

def fromPlace (v : HeightOneSpectrum (𝓞 N)) : Place N where
  ord x := by
    classical
    exact if h : x ∈ N then -WithZero.log (v.valuation N (⟨x,h⟩:N)) else 0
  one := by simp [show (⟨1,N.one_mem⟩:N) = 1 from rfl]
  mul := by
    intro x y hx hy nx ny
    simp only [dite_eq_left (N.mul_mem hx hy),dite_eq_left hx,dite_eq_left hy]
    let a : N := ⟨x,hx⟩
    let b : N := ⟨y,hy⟩
    change -WithZero.log (v.valuation N (a*b)) = _
    have na : a ≠ 0 := fun h => nx (congrArg Subtype.val h)
    have nb : b ≠ 0 := fun h => ny (congrArg Subtype.val h)
    rw [map_mul,WithZero.log_mul ((Valuation.ne_zero_iff _).mpr na)
      ((Valuation.ne_zero_iff _).mpr nb),neg_add]

variable (v : HeightOneSpectrum (𝓞 N))
lemma fromPlace_apply (x : 𝓞 N) :
    (fromPlace v).ord (x.val.val) = -WithZero.log (v.intValuation x) := by
  simp only [fromPlace,dite_eq_left x.val.property]
  rw [← v.valuation_of_algebraMap (K := N)]

lemma fromPlace_le (x : 𝓞 N) (hx : x ≠ 0) (k : ℕ) :
    (k:ℤ) ≤ (fromPlace v).ord x.val.val ↔ x ∈ v.asIdeal ^ k := by
  rw [fromPlace_apply,le_neg,WithZero.log_le_iff_le_exp (v.intValuation_ne_zero x hx),
      v.intValuation_le_pow_iff_mem]

lemma fromPlace_nonnegative (x : L) (hx : x ∈ N) (hint : IsIntegral ℤ x) (nx : x ≠ 0) :
    0 ≤ (fromPlace v).ord x := by
  let y : N := ⟨x,hx⟩
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff (N.val.restrictScalars ℤ) N.val.injective).mp hint
  let t : 𝓞 N := ⟨y,hy⟩
  have ht : t ≠ 0 := fun h => nx (congrArg (fun z : 𝓞 N => z.val.val) h)
  exact (fromPlace_le v t ht 0).mpr (by simp)

lemma fromPlace_once (x : 𝓞 N) (hx : x ∈ v.asIdeal) (h2 : x ∉ v.asIdeal ^ 2) :
    (fromPlace v).ord x.val.val = 1 := by
  have hn : x ≠ 0 := by rintro rfl; exact h2 (Ideal.zero_mem _)
  have lo := (fromPlace_le v x hn 1).mpr (by simpa using hx)
  have hi := mt (fromPlace_le v x hn 2).mp h2
  omega

def primeAbove (p : ℕ) (hp : p.Prime) (over : (p:𝓞 N) ∈ v.asIdeal)
    (unram : (p:𝓞 N) ∉ v.asIdeal ^ 2) : Above N p where
  toPlace := fromPlace v
  positive := fromPlace_nonnegative v
  unramified := by simpa using fromPlace_once v _ over unram
  unit q hq diff := by
    have hn : (q:𝓞 N) ∉ v.asIdeal := by
      intro h
      obtain ⟨a,b,e⟩ := (Nat.coprime_primes hq hp).mpr diff |>.cast (R := 𝓞 N)
      exact v.isPrime.ne_top (v.asIdeal.eq_top_iff_one.mpr (e ▸
        v.asIdeal.add_mem (v.asIdeal.mul_mem_left a h) (v.asIdeal.mul_mem_left b over)))
    have he := fromPlace_apply v (q:𝓞 N)
    rw [v.intValuation_eq_one_iff.mpr hn,WithZero.log_one,neg_zero] at he
    simpa using he

/-- A generator of a prime over p divides p. In an unramified
extension its valuation at any prime containing it is exactly one. -/
lemma first_power {p : ℕ} (hp : p.Prime) (over : (p:𝓞 N) ∈ v.asIdeal)
    (unram : (p:𝓞 N) ∉ v.asIdeal ^ 2) (x : 𝓞 N) (hm : x ∈ v.asIdeal) (hd : x ∣ (p:𝓞 N)) :
    (primeAbove v p hp over unram).ord x.val.val = 1 := by
  apply fromPlace_once v x hm
  intro hx
  obtain ⟨z,hz⟩ := hd
  exact unram (hz.symm ▸ (v.asIdeal^2).mul_mem_right z hx)

#print axioms first_power
end
end Seven.Tower.SignAction
