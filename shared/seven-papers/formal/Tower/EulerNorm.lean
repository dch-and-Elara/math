import Tower.EulerOrbit

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data Seven.Descent.FirstPair NumberField
noncomputable section

local notation "d" => Seven.Descent.FirstPair.radical
variable {N : IntermediateField ℚ L} {p q : ℕ} {P : Ideal O}
  (ι : K →ₐ[ℚ] L) (σ : Aut)

def value (x : 𝓞 K) : O := ⟨ι x.val,inject_integral ι x.property⟩
def mate (x : 𝓞 K) : O :=
  ⟨ι (star x.val),inject_integral ι (QuadraticAlgebra.isIntegral_star_iff.mpr x.property)⟩

lemma norm_int (flip : σ (ι d) = -ι d) (x : 𝓞 K) :
    value ι x * mate ι x * (act σ (value ι x) * act σ (mate ι x)) =
      ((Algebra.norm ℤ x : ℤ):O) := by
  apply Subtype.ext
  change ι x.val * ι (star x.val) * (σ (ι x.val) * σ (ι (star x.val))) =
    ((Algebra.norm ℤ x : ℤ) : L)
  rw [← map_mul σ,← map_mul ι,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      base_flip ι σ flip,← map_mul ι,← map_mul,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      ← IsScalarTower.algebraMap_apply,← norm_formula,← Algebra.coe_norm_int]
  simp

lemma test_norm (flip : σ (ι d) = -ι d) (x : 𝓞 K) (n : ℕ) :
    (value ι x ^ n - 1) * (mate ι x ^ n - 1) *
    ((act σ (value ι x) ^ n - 1) * (act σ (mate ι x) ^ n - 1)) =
     ((Algebra.norm ℤ (x^n-1) : ℤ):O) := by
  rw [← norm_int ι σ flip]
  apply Subtype.ext
  change (ι x.val ^ n - 1) * (ι (star x.val) ^ n - 1) *
    ((σ (ι x.val) ^ n - 1) * (σ (ι (star x.val)) ^ n - 1)) =
    ι (x.val^n-1) * ι (star (x.val^n-1)) * (σ (ι (x.val^n-1)) * σ (ι (star (x.val^n-1))))
  simp only [star_sub,star_pow,star_one,map_pow,map_one,map_sub]

lemma norm_nat (flip : σ (ι d) = -ι d) (x : 𝓞 K)
    (norm : Algebra.norm ℚ x.val = (q:ℚ)^2) :
    value ι x * mate ι x * (act σ (value ι x) * act σ (mate ι x)) = (q:O)^2 :=
  Subtype.ext (four_norm ι σ flip x.val q norm)

lemma prime_int (hp : p.Prime) (h : P.IsPrime) (over : (p : O) ∈ P) (z : ℤ) :
    (z : O) ∈ P ↔ (p:ℤ) ∣ z := by
  have hm := (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
    (Nat.prime_iff_prime_int.mp hp))).isMaximal (by simp [hp.ne_zero])
  have eq : Ideal.span ({(p:ℤ)} : Set ℤ) = Ideal.comap (Int.castRingHom O) P := by
    apply hm.eq_of_le
    · exact (Ideal.comap_isPrime P (Int.castRingHom O)).ne_top
    · rw [Ideal.span_singleton_le_iff_mem]
      simpa [Ideal.mem_comap] using over
  change z ∈ Ideal.comap (Int.castRingHom O) P ↔ _
  rw [← eq,Ideal.mem_span_singleton]

lemma euler_false (a : O) : euler p P a = false ↔ a^((p*p-1)/2)-1 ∈ P := by
  simp [euler,← Ideal.Quotient.eq_zero_iff_mem,sub_eq_zero]

/-- The Euler bit is intrinsic. Its definition needs no arbitrary
choice of prime above p and not even a choice of embedding. -/
def cross (x : 𝓞 K) (p : ℕ) : Bool := by
  classical
  exact decide (¬ (p : ℤ) ∣ Algebra.norm ℤ (x^((p*p-1)/2)-1))

theorem intrinsic [Normal ℚ N] (inside : ∀ x, ι x ∈ N) (flip : σ (ι d) = -ι d)
    (invol : ∀ x, σ (σ (ι x)) = ι x) (h : AtPrime N p P σ)
    (hp : p.Prime) (odd : Odd p) (hq : q.Prime) (ne : q ≠ p)
    (x : 𝓞 K) (norm : Algebra.norm ℚ x.val = (q:ℚ)^2) :
    cross x p = euler p P (value ι x) := by
  have ab := euler_pair h hp odd hq ne (value ι x) (mate ι x)
    (inside _) (inside _) (norm_nat ι σ flip x norm)
  have ac := euler_act h (value ι x) (inside _) (closed σ (inside _)) (invol _)
  have bd := euler_act h (mate ι x) (inside _) (closed σ (inside _)) (invol _)
  have eq : cross x p = false ↔ euler p P (value ι x) = false := by
    unfold cross
    rw [decide_eq_false_iff_not,not_not,← prime_int hp h.1 h.2.1,← test_norm ι σ flip]
    simp only [h.1.mul_mem_iff_mem_or_mem,← euler_false,ac,bd,← ab,or_self]
  exact Bool.eq_iff_iff.mpr (by cases ha : cross x p <;> cases hb : euler p P (value ι x) <;>
    simp_all)

lemma unit_at (hp : p.Prime) (hne : 2 ≠ p) (hq : q.Prime) (ne : q ≠ p)
    (h : AtPrime N p P σ) (flip : σ (ι d) = -ι d) (x : 𝓞 K)
    (norm : Algebra.norm ℚ x.val = (q:ℚ)^2) : (2:O)*value ι x ∉ P := by
  have h2 : (2:O) ∉ P := by simpa using nonzero hp h.1 h.2.1 Nat.prime_two hne
  intro e
  have m := (h.1.mem_or_mem e).resolve_left h2
  have k := P.mul_mem_right (act σ (value ι x) * act σ (mate ι x)) (P.mul_mem_right (mate ι x) m)
  rw [norm_nat ι σ flip x norm,pow_two] at k
  exact nonzero hp h.1 h.2.1 hq ne ((h.1.mem_or_mem k).elim id id)

#print axioms intrinsic
end
end Seven.Tower.SignAction
