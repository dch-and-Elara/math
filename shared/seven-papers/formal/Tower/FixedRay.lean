import Tower.FixedExtension

namespace Seven.Tower.FixedField

open NumberField IntermediateField Seven.Descent.FirstPair
open Seven.Tower.SignAction Seven.Tower.Primes.Data
noncomputable section

def integerMap {k : Type} [Field k] [Algebra ℚ k] (ι : k →ₐ[ℚ] L) : 𝓞 k →+* IntClosure where
  toFun x := ⟨ι x.val,IsIntegral.map (ι.restrictScalars ℤ) x.property⟩
  map_one' := Subtype.ext (map_one ι)
  map_zero' := Subtype.ext (map_zero ι)
  map_mul' x y := Subtype.ext (map_mul ι x.val y.val)
  map_add' x y := Subtype.ext (map_add ι x.val y.val)

/-- The relevant consequences of congruence modulo the narrow ray:
positivity of the ratio and a dyadic-local denominator for its finite congruence. -/
def RayCongruent {k : Type} [Field k] [NumberField k] (m : ℕ) (x y : 𝓞 k) : Prop :=
  (∀ φ : k →+* ℝ, ∃ t : ℝ, 0 < t ∧ φ x.val = φ y.val * t) ∧
  ∀ I : Ideal (𝓞 k), I.IsPrime → (m:𝓞 k) ∈ I →
    ∃ a b : 𝓞 k, b ∉ I ∧ x*b = y*(b+(m:𝓞 k)*a)

def RayFrobenius {k : Type} [Field k] [NumberField k] (ι : k →ₐ[ℚ] L)
    (R : FieldInClosure) (P : Ideal IntClosure) (g : Aut) : Prop :=
  P.IsPrime ∧ ∀ x : IntClosure, x.val ∈ R →
    Ideal.Quotient.mk P (act g x) =
      (Ideal.Quotient.mk P x)^(Ideal.absNorm (P.comap (integerMap ι)))

/-- The narrow ray field of the integral modulus (m) with all real places.
The kernel clause is the principal-ideal case of the Artin isomorphism. -/
structure NarrowRayField {k : Type} [Field k] [NumberField k]
    (ι : k →ₐ[ℚ] L) (m : ℕ) where
  field : FieldInClosure
  [finite : FiniteDimensional ℚ field]
  base : ι.fieldRange ≤ field
  unramified : ∀ p, p.Prime → ¬p ∣ m → Unramified ι.fieldRange p → Unramified field p
  principal_kernel : ∀ (P Q : Ideal IntClosure) (g : Aut) (x y : 𝓞 k) (p q : ℕ),
    p.Prime → q.Prime → ¬p ∣ m → ¬q ∣ m →
    (p:IntClosure) ∈ P → (q:IntClosure) ∈ Q →
    (∀ x, g (ι x) = ι x) →
    RayFrobenius ι field P g → RayFrobenius ι field Q g →
    P.comap (integerMap ι) = Ideal.span {x} → Q.comap (integerMap ι) = Ideal.span {y} →
    ∃ u : (𝓞 k)ˣ, RayCongruent m (u.val*x) y

attribute [instance] NarrowRayField.finite

def NarrowRayExistence : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (ι : k →ₐ[ℚ] L) (m : ℕ),
    0 < m → 2 ∣ m → Nonempty (NarrowRayField ι m)

structure RealChart (V : LocalSymbol) where
  φ : K →+* ℝ
  into : ℝ →+* V.C
  commute : ∀ x : K, into (φ x) = V.emb x

structure DyadicChart (V : LocalSymbol) where
  prime : Ideal (𝓞 K)
  prime_isPrime : prime.IsPrime
  above_two : (2:𝓞 K) ∈ prime
  R : Type
  [ring : CommRing R]
  maximal : Ideal R
  [henselian : HenselianRing R maximal]
  two_mem : (2:R) ∈ maximal
  intMap : 𝓞 K →+* R
  into : R →+* V.C
  commute : ∀ x : 𝓞 K, into (intMap x) = V.emb x.val
  unit_of_notMem : ∀ x : 𝓞 K, x ∉ prime → IsUnit (intMap x)

attribute [instance] DyadicChart.ring DyadicChart.henselian

def HasRayCharts (S : Finset LocalSymbol) : Prop :=
  ∀ V ∈ S, Nonempty (RealChart V) ∨ Nonempty (DyadicChart V)

theorem DyadicChart.rayLocal {V : LocalSymbol} (C : DyadicChart V) {m : ℕ}
    (h₈ : 8 ∣ m) {x y : 𝓞 K} (h : RayCongruent m x y) : RayLocal V x y := by
  have hm : (m:𝓞 K) ∈ C.prime := by
    obtain ⟨n,hn⟩ := (show 2 ∣ 8 by decide).trans h₈
    rw [hn,Nat.cast_mul]
    exact C.prime.mul_mem_right _ C.above_two
  obtain ⟨a,b,hb,he⟩ := h.2 C.prime C.prime_isPrime hm
  obtain ⟨u,hu⟩ := C.unit_of_notMem b hb
  let t : C.R := (m/8 : ℕ) * C.intMap a * ((u⁻¹ : C.Rˣ) : C.R)
  have hcast : (8:C.R) * ((m/8:ℕ):C.R) = m := by
    rw [← Nat.cast_ofNat,← Nat.cast_mul,Nat.mul_div_cancel' h₈]
  have hmul : (1+8*t) * C.intMap b = C.intMap b + (m:C.R) * C.intMap a := by
    calc
      _ = C.intMap b + (8 * ((m/8:ℕ):C.R)) * C.intMap a *
          (((u⁻¹ : C.Rˣ) : C.R) * C.intMap b) := by unfold t; ring
      _ = _ := by rw [hcast,← hu,Units.inv_mul,mul_one]
  have himage := congrArg C.into hmul
  conv at himage => lhs; rw [map_mul]
  conv at himage => rhs; rw [map_add,map_mul,map_natCast,C.commute,C.commute]
  have hh := congrArg (C.into.comp C.intMap) he
  simp only [map_mul,map_add,map_natCast,RingHom.comp_apply,C.commute] at hh
  refine Or.inr ⟨C.R,C.ring,C.maximal,C.henselian,C.into,t,C.two_mem,?_⟩
  apply mul_right_cancel₀ ((C.unit_of_notMem b hb).map C.into).ne_zero
  rw [mul_assoc,himage,C.commute]
  exact hh

theorem rayCongruent_local {S : Finset LocalSymbol} (C : HasRayCharts S)
    {m : ℕ} (h₈ : 8 ∣ m) {x y : 𝓞 K} (h : RayCongruent m x y) :
    ∀ V ∈ S, RayLocal V x y := by
  intro V hV
  rcases C V hV with ⟨⟨W⟩⟩ | ⟨⟨W⟩⟩
  · obtain ⟨t,ht,he⟩ := h.1 W.φ
    exact Or.inl ⟨W.into,t,ht,by simpa only [map_mul,W.commute] using congrArg W.into he⟩
  · exact W.rayLocal h₈ h

theorem normal_rayLaw (ι : K →ₐ[ℚ] L) (R : NarrowRayField ι modulus)
    {S : Finset LocalSymbol} (C : HasRayCharts S) (D : SeedInput (normalField ι R.field))
    (hd : D.incl = ι) : D.fixed.RayLaw S := by
  intro P Q g x y p q hp hq hP hQ hfix hP' hQ' ex ey
  have incl_eq : D.fixed.incl = ι := hd
  have cop (n : ℕ) (h : D.fixed.good n) : ¬n ∣ modulus :=
    prime_not_dvd_modulus h.1 h.2.1
  have lower {P : Ideal IntClosure} (hP : D.fixed.Relative P g) : RayFrobenius ι R.field P g := by
    refine ⟨hP.1,fun z hz => ?_⟩
    have hh := hP.2 z (ray_le_normal ι R.field hz)
    have he : D.fixed.contracted P = P.comap (integerMap ι) := by
      rw [Fixed.contracted,incl_eq]
      rfl
    rwa [he] at hh
  have eq (P : Ideal IntClosure) : D.fixed.contracted P = P.comap (integerMap ι) := by
    rw [Fixed.contracted,incl_eq]
    rfl
  obtain ⟨u,hu⟩ := R.principal_kernel P Q g x y p q hp.1 hq.1 (cop p hp) (cop q hq)
    hP hQ (by simpa only [incl_eq] using hfix) (lower hP') (lower hQ')
    ((eq P).symm.trans ex) ((eq Q).symm.trans ey)
  exact ⟨u,rayCongruent_local C eight_dvd_modulus hu⟩

end
end Seven.Tower.FixedField
