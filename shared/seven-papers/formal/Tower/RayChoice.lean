import Tower.HilbertBit
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data IsDedekindDomain
noncomputable section

variable {N : IntermediateField ℚ L} [IsGalois ℚ N]
namespace Fixed
variable (T : Fixed N)

/-- The restriction of an automorphism to a ray field inside N is
a relative Frobenius, expressed by congruence on integral elements. -/
def Relative (P : Ideal O) (g : Aut) : Prop :=
  P.IsPrime ∧ ∀ x : O, x.val ∈ N →
    Ideal.Quotient.mk P (act g x) =
      (Ideal.Quotient.mk P x)^(Ideal.absNorm (T.contracted P))

theorem relative [FiniteDimensional ℚ N] {p : ℕ} {P : Ideal O} {c : Bool} (hp : T.good p)
    (h : AtPrime N p P (T.frob c)) : T.Relative P (T.frob c * T.frob c) := by
  refine ⟨h.1,fun x hx => ?_⟩
  rw [T.degree h hp.1 (T.good_big hp),pow_two]
  exact h.two hx (closed _ hx)

def Presents (p : ℕ) (x : 𝓞 K) := ∃ P : Ideal O,
    AtPrime N p P (T.frob (side p)) ∧ T.contracted P = principal x

/-- Ray reciprocity in the principal case. The two restrictions on N
have the same relative Frobenius on the subfield with the given modulus. -/
def RayLaw (places : Finset LocalSymbol) : Prop :=
  ∀ (P Q : Ideal O) (g : Aut) (x y : 𝓞 K) (p q : ℕ),
    T.good p → T.good q → (p:O) ∈ P → (q:O) ∈ Q →
    (∀ x, g (T.incl x) = T.incl x) →
    T.Relative P g → T.Relative Q g →
    T.contracted P = principal x → T.contracted Q = principal y →
    ∃ u : (𝓞 K)ˣ, ∀ V ∈ places, RayLocal V (u.val * x) y

variable [FiniteDimensional ℚ N]

lemma realize {p : ℕ} (unram : T.Unramified) (hp : T.good p) {x : 𝓞 K}
    (present : T.Presents p x) :
    Algebra.norm ℚ x.val = (p:ℚ)^2 ∧ ∃ v : Above N p, v.ord (T.incl x.val) = 1 := by
  obtain ⟨P,h,g⟩ := present
  exact (T.takePlace unram hp h).realize hp.1 g

def admissible (p : ℕ) (x : 𝓞 K) (places : Finset LocalSymbol) : Prop :=
  (p = 797 → x = gammaP) ∧ (p = 1181 → x = gammaQ) ∧
    (T.good p → T.Presents p x ∧ ∀ V ∈ places, V.same x (initial (side p)))

theorem tune (unram : T.Unramified) (anchors : T.Anchored)
    {places : Finset LocalSymbol} (ray : T.RayLaw places) (p : ℕ) :
    ∃ x : 𝓞 K, T.admissible p x places := by
  have seeddata (c : Bool) : T.Presents (seed c) (initial c) ∧
      ∀ V ∈ places, V.same (initial c) (initial (side (seed c))) := by
    unfold Presents
    rw [seed_side]
    exact ⟨anchors c,fun V _ => ⟨1,one_ne_zero,by simp⟩⟩
  by_cases h₀ : p = 797
  · subst p; exact ⟨gammaP,fun _ => rfl,by intro h; omega,fun _ => seeddata false⟩
  by_cases h₁ : p = 1181
  · subst p; exact ⟨gammaQ,fun h => (h₀ h).elim,fun _ => rfl,fun _ => seeddata true⟩
  by_cases hp : T.good p
  · obtain ⟨P,h⟩ := hp.2.2
    obtain ⟨Q,b,eq⟩ := anchors (side p)
    let M := T.takePlace unram hp h
    obtain ⟨x,hx⟩ := M.generator
    obtain ⟨u,hu⟩ := ray P Q _ x (initial (side p)) p (seed (side p)) hp (T.seed_good _)
      h.2.1 b.2.1 (T.invol _) (T.relative hp h) (T.relative (T.seed_good _) b) hx eq
    have new : T.Presents p (u.val*x) := by
      refine ⟨P,h,?_⟩
      rw [principal,Ideal.span_singleton_mul_left_unit u.isUnit]
      exact hx
    have nz : (u.val*x).val ≠ 0 := by
      intro he
      have e := (T.realize unram hp new).1
      rw [he,Algebra.norm_zero] at e
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.1.ne_zero : (p:ℚ) ≠ 0) e.symm
    exact ⟨_,fun e => (h₀ e).elim,fun e => (h₁ e).elim,fun _ =>
      ⟨new,fun V hV => (hu V hV).square nz⟩⟩
  · exact ⟨1,fun e => (h₀ e).elim,fun e => (h₁ e).elim,fun g => (hp g).elim⟩

end Fixed
#print axioms Fixed.tune
end
end Seven.Tower.SignAction
