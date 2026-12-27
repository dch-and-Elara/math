import Tower.Galois
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Finite.Basic

open NumberField Ideal
open scoped Pointwise

namespace Seven.Tower.Primes.Data
noncomputable section
variable (D : Data)

theorem normNumberField (n : ℕ) : NumberField (D.K n) := by
  have h : Module.Finite ℚ (D.K n) := by
    rw [D.generated]
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact NumberField.of_module_finite ℚ _

theorem normGalois (n : ℕ) : IsGalois ℚ (D.K n) := by
  let _ : Normal ℚ (D.K n) := D.normal n
  exact IsGalois.mk

attribute [local instance] normNumberField normGalois

theorem square_aut {n : ℕ} (σ : Gal(D.K n/ℚ)) : σ ^ 2 = 1 := by
  apply D.gen_ext (D.generated n)
  intro i _
  change σ (σ (D.z i)) = D.z i
  have h : σ (D.z i)^2 = D.z i^2 := by rw [← map_pow,D.zsq,σ.commutes]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e | e <;> simp [e]

def primeZ (p : ℕ) : Ideal ℤ := Ideal.span {(p:ℤ)}
theorem primeZ_max {p : ℕ} (hp : p.Prime) : (primeZ p).IsMaximal :=
  (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
    (Nat.prime_iff_prime_int.mp hp))).isMaximal (by simp [hp.ne_zero])

def residue (n p : ℕ) : ℕ := (primeZ p).inertiaDegIn (𝓞 (D.K n))
abbrev Places (n p : ℕ) := ↥((primeZ p).primesOver (𝓞 (D.K n)))

attribute [local instance] Ideal.Quotient.field in
theorem residue_one_two (n p : ℕ) (hp : p.Prime) :
    D.residue n p = 1 ∨ D.residue n p = 2 := by
  let _ := primeZ_max hp
  obtain ⟨⟨P,hP,hL⟩⟩ := (inferInstance : Nonempty (D.Places n p))
  have hn : primeZ p ≠ ⊥ := by simp [primeZ,hp.ne_zero]
  have hn' := Ideal.ne_bot_of_liesOver_of_ne_bot hn P
  have hpm : P.IsMaximal := hP.isMaximal hn'
  have hf := Ring.HasFiniteQuotients.finiteQuotient hn
  have hf' := Ring.HasFiniteQuotients.finiteQuotient hn'
  let _ := Fintype.ofFinite (ℤ ⧸ primeZ p)
  let _ := Fintype.ofFinite ((𝓞 (D.K n)) ⧸ P)
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ primeZ p) ((𝓞 (D.K n)) ⧸ P)
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective (Gal(D.K n/ℚ)) (primeZ p) P φ
  have h2 : σ ^ 2 = 1 := Subtype.ext (D.square_aut σ.val)
  have hf2 : φ ^ 2 = 1 := by rw [← hσ,← map_pow,h2,map_one]
  apply Nat.dvd_prime Nat.prime_two |>.mp
  unfold residue
  rw [inertiaDegIn_eq_inertiaDeg (primeZ p) P (Gal(D.K n/ℚ)),
    inertiaDeg_eq_of_isMaximal (primeZ p) P,
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact orderOf_dvd_of_pow_eq_one hf2

def intRad : ℕ → ℤ
  | 0 => -79
  | 1 => -19*85121
  | j+2 => (D.P j : ℤ) * D.Q j

theorem sq_intRad {n : ℕ} (i : Fin n) : D.z i ^ 2 = (D.intRad i : D.K n) := by
  rw [D.zsq,show D.radicand i = (D.intRad i : ℚ) by
    cases i with
    | mk a ha => match a with
      | 0 | 1 | j+2 => norm_num [radicand,intRad],map_intCast]

def zInt {n : ℕ} (i : Fin n) : 𝓞 (D.K n) :=
  ⟨D.z i, IsIntegral.of_pow (n := 2) (by decide) (by rw [D.sq_intRad]; exact isIntegral_intCast _)⟩

theorem zInt_sq {n : ℕ} (i : Fin n) : D.zInt i ^ 2 = (D.intRad i : 𝓞 (D.K n)) := by
  apply Subtype.ext
  change algebraMap (𝓞 (D.K n)) (D.K n) (D.zInt i ^ 2) =
    algebraMap (𝓞 (D.K n)) (D.K n) (D.intRad i : 𝓞 (D.K n))
  rw [map_pow,map_intCast]
  exact D.sq_intRad i

theorem integer_mem {n p : ℕ} (P : Ideal (𝓞 (D.K n))) [P.LiesOver (primeZ p)] (a : ℤ) :
    (a : 𝓞 (D.K n)) ∈ P ↔ (p:ℤ) ∣ a := by
  rw [← Ideal.mem_span_singleton]
  exact (Ideal.mem_of_liesOver P (primeZ p) a).symm

end
#print axioms residue_one_two
end Seven.Tower.Primes.Data
