import Tower.FixedRay

namespace Seven.Tower.FixedField

open NumberField Seven.Descent.FirstPair Seven.Tower.SignAction
open Seven.Tower.Primes.Data
noncomputable section

abbrev OddPlace := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥ ∧ (2 : 𝓞 K) ∉ I}

/-- Hilbert reciprocity in additive signs, with the odd local formulas.
The finite sum omits the complex places, where the symbol is trivial. -/
structure HilbertSymbols where
  places : Finset LocalSymbol
  charts : HasRayCharts places
  odd : 𝓞 K → 𝓞 K → OddPlace →₀ ZMod 2
  product : ∀ a b : 𝓞 K, a ≠ 0 → b ≠ 0 →
    ((places.filter fun V => V.atPair a b).card : ZMod 2) +
      (∑ I ∈ (odd a b).support, odd a b I) = 0
  unit_unit : ∀ (I : OddPlace) (a b : 𝓞 K), a ∉ I.val → b ∉ I.val → odd a b I = 0
  unit_uniformizer : ∀ (I : OddPlace) (a b : 𝓞 K),
    a ∉ I.val → principal b = I.val → odd a b I = ((nonsquare I.val a).toNat : ZMod 2)
  symmetric : ∀ (I : OddPlace) (a b : 𝓞 K), odd a b I = odd b a I
  diagonal : ∀ (I : OddPlace) (a : 𝓞 K), a ≠ 0 → odd a a I = odd a (-1) I

private theorem coprime_cast (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsCoprime (p:𝓞 K) (q:𝓞 K) := by
  have h := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hne (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one))
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom (𝓞 K))

private theorem two_not_mem {p : ℕ} {I : Ideal (𝓞 K)} (hp : p.Prime) (hne : p ≠ 2)
    (hi : I.IsPrime) (hov : (p:𝓞 K) ∈ I) : (2:𝓞 K) ∉ I := by
  intro h₂
  obtain ⟨a,b,he⟩ := coprime_cast p 2 hp Nat.prime_two hne
  exact hi.one_notMem (he ▸ I.add_mem (I.mul_mem_left a hov) (I.mul_mem_left b h₂))

private theorem principal_ne_zero {p : ℕ} {a : 𝓞 K} (hp : p.Prime)
    (hov : (p:𝓞 K) ∈ principal a) : a ≠ 0 := by
  rintro rfl
  exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p:𝓞 K) ≠ 0)
    (by simpa [principal] using hov)

private def oddAt {p : ℕ} {a : 𝓞 K} (hp : p.Prime) (hne : p ≠ 2)
    (hi : (principal a).IsPrime) (hov : (p:𝓞 K) ∈ principal a) : OddPlace :=
  ⟨principal a,hi,mt Ideal.span_singleton_eq_bot.mp (principal_ne_zero hp hov),
    two_not_mem hp hne hi hov⟩

private theorem mem_only {I : OddPlace} {a : 𝓞 K} (ha : a ≠ 0)
    (hpr : (principal a).IsPrime) (hm : a ∈ I.val) : I.val = principal a :=
  ((hpr.isMaximal (mt Ideal.span_singleton_eq_bot.mp ha)).eq_of_le I.property.1.ne_top
    ((Ideal.span_singleton_le_iff_mem I.val).mpr hm)).symm

private theorem distinct_principals {p q : ℕ} {a b : 𝓞 K} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hI : (principal a).IsPrime)
    (ha : (p:𝓞 K) ∈ principal a) (hb : (q:𝓞 K) ∈ principal b) :
    principal a ≠ principal b := by
  intro he
  obtain ⟨u,v,huv⟩ := coprime_cast p q hp hq hne
  exact hI.one_notMem (huv ▸ (principal a).add_mem
    ((principal a).mul_mem_left u ha) ((principal a).mul_mem_left v (he.symm ▸ hb)))

private theorem sum_on {f : OddPlace →₀ ZMod 2} {s : Finset OddPlace}
    (h : ∀ i ∉ s, f i = 0) :
    (∑ i ∈ f.support, f i) = ∑ i ∈ s, f i := by
  apply Finset.sum_subset
  · intro i hi
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (h i hn)
  · intro i _ hi
    exact Finsupp.notMem_support_iff.mp hi

private theorem parity {n k : ℕ} (h : (n:ZMod 2) + (k:ZMod 2) = 0) :
    (n%2 == 1) = (k%2 == 1) := by
  have hz : (n+k)%2 = 0 := by
    simpa only [← Nat.cast_add,ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val h
  rw [show n%2 = k%2 by omega]

private theorem bool_parity (b c : Bool) : ((b.toNat + c.toNat)%2 == 1) = (b ^^ c) := by
  cases b <;> cases c <;> decide

private theorem square_neg_one {p : ℕ} {I : Ideal (𝓞 K)} (hp : p.Prime) (hb : 3 < p)
    (hi : I.IsPrime) (hov : (p:𝓞 K) ∈ I) (hc : Ideal.absNorm I = p^2) :
    SquareAt I (-1) := by
  have hu : (-1 : 𝓞 K) ∉ I := by simpa using hi.one_notMem
  apply (finite_euler hp hb hi hov hc _ hu).mpr
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have he : p*p = 4*(k*k+k)+1 := by rw [hk]; ring
  have hev : Even ((p*p-1)/2) := ⟨k*k+k,by omega⟩
  rw [hev.neg_pow,one_pow,sub_self]
  exact I.zero_mem

theorem HilbertSymbols.productLaw (H : HilbertSymbols) : ProductLaw H.places := by
  classical
  constructor
  · intro a b p q hp hq hpbig hqbig hne ha hb hap hbq _ _
    let A := oddAt hp (by omega) ha hap
    let B := oddAt hq (by omega) hb hbq
    have nzA := principal_ne_zero hp hap
    have nzB := principal_ne_zero hq hbq
    have hn := distinct_principals hp hq hne ha hap hbq
    have hab : A ≠ B := fun he => hn (congrArg Subtype.val he)
    have haB : a ∉ B.val := fun he => hn (mem_only nzA ha he).symm
    have hbA : b ∉ A.val := fun he => hn (mem_only nzB hb he)
    let f := H.odd a b
    have hsum : (∑ I ∈ f.support, f I) = f A + f B := by
      rw [sum_on (s := {A,B})]
      · simp [hab]
      · intro I hI
        have na : a ∉ I.val := fun he =>
          hI (by have hEq : I = A := Subtype.ext (mem_only nzA ha he); simp [hEq])
        have nb : b ∉ I.val := fun he =>
          hI (by have hEq : I = B := Subtype.ext (mem_only nzB hb he); simp [hEq])
        exact H.unit_unit I a b na nb
    have eq := H.product a b nzA nzB
    change _ + (∑ I ∈ f.support, f I) = _ at eq
    rw [hsum] at eq
    have eqA : f A = (nonsquare (principal a) b).toNat := by
      exact (H.symmetric A a b).trans (H.unit_uniformizer A b a hbA rfl)
    have eqB : f B = (nonsquare (principal b) a).toNat := H.unit_uniformizer B a b haB rfl
    rw [eqA,eqB,← Nat.cast_add] at eq
    simpa only [bool_parity,Bool.xor_comm] using (parity eq).symm
  · intro a p hp hbig ha hap hcard
    let A := oddAt hp (by omega) ha hap
    have nz := principal_ne_zero hp hap
    let f := H.odd a a
    have hsum : (∑ I ∈ f.support, f I) = f A := by
      rw [sum_on (s := {A})]
      · simp
      · intro I hI
        have na : a ∉ I.val := fun he =>
          hI (by have hEq : I = A := Subtype.ext (mem_only nz ha he); simp [hEq])
        exact H.unit_unit I a a na na
    have hA : f A = 0 := by
      have hs := square_neg_one hp hbig ha hap hcard
      have hunit : (-1:𝓞 K) ∉ A.val := by
        change (-1:𝓞 K) ∉ principal a
        simpa using ha.one_notMem
      change H.odd a a A = 0
      rw [H.diagonal A a nz,H.symmetric A a (-1),H.unit_uniformizer A (-1) a hunit rfl]
      change ((nonsquare (principal a) (-1)).toNat : ZMod 2) = 0
      simp [nonsquare,hs]
    have eq := H.product a a nz nz
    change _ + (∑ I ∈ f.support, f I) = _ at eq
    rw [hsum,hA] at eq
    exact parity (k := 0) eq

end
end Seven.Tower.FixedField
