import Descent.GlobalBasis
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Localization.FractionRing

namespace Seven.Descent.Global

open NumberField
noncomputable section

/- The first-pair completion argument, here uniform in both fields and all
   nonzero principal primes of their full rings of integers. -/
variable {a : Side}

abbrev completeAt (I : Ideal (O a)) := AdicCompletion I (O a)

def LocalSquare (I : Ideal (O a)) (x : (O a)) : Prop :=
  IsSquare (algebraMap (O a) (completeAt I) x)

def SquareAt (I : Ideal (O a)) (x : (O a)) : Prop := IsSquare (Ideal.Quotient.mk I x)

theorem reduce_square {I : Ideal (O a)} {x : (O a)} (h : LocalSquare I x) : SquareAt I x := by
  obtain ⟨r,hr⟩ := h
  refine ⟨AdicCompletion.evalOneₐ I r, ?_⟩
  rw [← map_mul, ← hr]
  rfl

theorem completion_unit {I : Ideal (O a)} [I.IsMaximal] {x : (O a)} (hx : x ∉ I) :
    IsUnit (algebraMap (O a) (completeAt I) x) := by
  let f := algebraMap (O a) (completeAt I)
  let J := I.map f
  let _ : IsAdicComplete J (completeAt I) :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  let q := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.field I
  have hne : q x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective ((q x)⁻¹)
  have hmem : x*b-1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    rw [map_sub,map_one,map_mul,show q b = _ from hb,mul_inv_cancel₀ hne,sub_self]
  apply isUnit_of_mul_isUnit_left (y := f b)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson J
  simpa [f,map_mul] using (Ideal.mem_map_of_mem f hmem)

theorem local_square_iff {I : Ideal (O a)} [I.IsMaximal] {x : (O a)}
    (h2 : (2 : (O a)) ∉ I) (hx : x ∉ I) : LocalSquare I x ↔ SquareAt I x := by
  refine ⟨reduce_square, ?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hu : u ∉ I := by
    intro hh
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh, zero_mul] at hb
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  have he : x - u^2 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,sq,← hb,sub_self]
  let f := algebraMap (O a) (completeAt I)
  let J := I.map f
  let _ : IsAdicComplete J (completeAt I) :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have ht : IsUnit (2 : completeAt I) := by simpa [map_ofNat] using completion_unit h2
  apply square_of_unit_derivative (I := J) (ht.mul (completion_unit hu))
  simpa [f] using (Ideal.mem_map_of_mem f he)

/-- Exact order one at a nonzero ideal prime. -/
def Once (g x : (O a)) := ∃ u : (O a), x = g * u ∧ u ∉ ideal g

theorem Once.not_square {g x : (O a)} (hg : g ≠ 0) (hi : (ideal g).IsPrime)
    (h : Once g x) : ¬LocalSquare (ideal g) x := by
  obtain ⟨u,rfl,hu⟩ := h
  rintro ⟨r,hr⟩
  let I := ideal g
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 2 r)
  have hm : g*u - b*b ∈ I^2 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul (Ideal.Quotient.mk (I^2)) b b,hb,← map_mul,← hr]
    exact sub_self _
  have hb' : b*b ∈ I := by
    have hh := (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) hm
    exact (I.sub_mem_iff_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))).mp hh
  have hbI : b ∈ I := (hi.mem_or_mem hb').elim id id
  have hx : g*u ∈ I^2 := by
    simpa using (I^2).add_mem hm (show b*b ∈ I^2 by rw [sq]; exact Ideal.mul_mem_mul hbI hbI)
  rw [show I = Ideal.span {g} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton,sq] at hx
  obtain ⟨v,hv⟩ := hx
  exact hu (Ideal.mem_span_singleton.mpr ⟨v,mul_left_cancel₀ hg (hv.trans (mul_assoc _ _ _))⟩)

open IsLocalRing

variable {A : Type*} [CommRing A]

/-- Separatedness gives a finite order for every nonzero element. -/
private theorem decompose (t : A) (J : Ideal A) [J.IsMaximal] [IsAdicComplete J A]
    (ht : J = Ideal.span {t}) (x : A) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : A), IsUnit u ∧ x = t^n * u := by
  classical
  let _ := isLocalRing_of_isAdicComplete_maximal J
  have ex : ∃ n : ℕ, ¬ t^n ∣ x := by
    by_contra! h
    apply hx
    apply IsHausdorff.haus' (I := J)
    intro n
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,ht,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    simpa using h n
  let n := Nat.find ex
  have hn : ¬t^n ∣ x := Nat.find_spec ex
  have hp : n ≠ 0 := by intro h; simp [h] at hn
  have hprev : t^(n-1) ∣ x := by
    exact of_not_not (Nat.find_min ex (show n - 1 < n by omega))
  obtain ⟨u,hu⟩ := hprev
  refine ⟨n-1,u,?_,hu⟩
  by_contra h
  have hm : u ∈ maximalIdeal A := h
  rw [← IsLocalRing.eq_maximalIdeal (show J.IsMaximal from inferInstance),ht,
    Ideal.mem_span_singleton] at hm
  apply hn
  have hd := mul_dvd_mul (dvd_refl (t^(n-1))) hm
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n),← hu] at hd
  exact hd

private theorem total_dvd (t : A) (J : Ideal A) [J.IsMaximal] [IsAdicComplete J A]
    (ht : J = Ideal.span {t}) (a b : A) : a ∣ b ∨ b ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨m,u,hu,rfl⟩ := decompose t J ht a ha
  obtain ⟨n,v,hv,rfl⟩ := decompose t J ht b hb
  rcases le_total m n with h|h
  · exact .inl (mul_dvd_mul (pow_dvd_pow t h) hu.dvd)
  · exact .inr (mul_dvd_mul (pow_dvd_pow t h) hv.dvd)

private theorem domain_of_powers (t : A) (J : Ideal A) [J.IsMaximal] [IsAdicComplete J A]
    (ht : J = Ideal.span {t}) (hpow : ∀ n : ℕ, t^n ≠ 0) : IsDomain A := by
  have h := isLocalRing_of_isAdicComplete_maximal J
  refine (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr ⟨⟨?_⟩, inferInstance⟩
  intro a b hab
  by_contra! hne
  obtain ⟨m,u,hu,rfl⟩ := decompose t J ht a hne.1
  obtain ⟨n,v,hv,rfl⟩ := decompose t J ht b hne.2
  rw [mul_mul_mul_comm,← pow_add] at hab
  exact hpow (m+n) ((hu.mul hv).mul_right_cancel (hab.trans (zero_mul _).symm))

private theorem fraction_iff [IsDomain A] (total : ∀ a b : A, a ∣ b ∨ b ∣ a) (x : A) :
    IsSquare (algebraMap A (FractionRing A) x) ↔ IsSquare x := by
  let f := algebraMap A (FractionRing A)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A r
    have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have he : x * (b*b) = a*a := by
      apply hf
      rw [map_mul,map_mul,map_mul]
      exact (eq_div_iff (mul_ne_zero ((map_ne_zero_iff f hf).mpr hb')
        ((map_ne_zero_iff f hf).mpr hb'))).mp (hr.trans (div_mul_div_comm _ _ _ _))
    rcases total b a with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · refine ⟨u,mul_right_cancel₀ (mul_ne_zero hb' hb') ?_⟩
      rw [he]
      ring
    · have ha := left_ne_zero_of_mul hb'
      have hu : x*(u*u) = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero ha ha)
        rw [one_mul]
        convert he using 1
        ring
      refine ⟨x*u,?_⟩
      linear_combination -x*hu
  · rintro ⟨u,rfl⟩
    exact ⟨f u,map_mul f u u⟩

def FieldSquare (I : Ideal (O a)) (x : (O a)) :=
  IsSquare (algebraMap (completeAt I) (FractionRing (completeAt I))
    (algebraMap (O a) (completeAt I) x))

theorem completion_domain {g : (O a)} (hg : g ≠ 0) (hm : (ideal g).IsMaximal) :
    IsDomain (completeAt (ideal g)) := by
  let I := ideal g
  let f := algebraMap (O a) (completeAt I)
  let J := I.map f
  have hfg := I.fg_of_isNoetherianRing
  let _ : I.IsMaximal := hm
  let _ : J.IsMaximal := AdicCompletion.isMaximal_map_of_le I I le_rfl hfg
  let _ : IsAdicComplete J (completeAt I) := AdicCompletion.isAdicComplete_self I hfg
  apply domain_of_powers (f g) J ((Ideal.map_span f {g}).trans (congrArg Ideal.span (by rw [Set.image_singleton])))
  intro n h
  have hv : Ideal.Quotient.mk (I^(n+1)) (g^n) = 0 := by
    rw [← AdicCompletion.evalₐ_of]
    change AdicCompletion.evalₐ I (n+1) (f (g^n)) = 0
    rw [map_pow,h,map_zero]
  have hd := Ideal.Quotient.eq_zero_iff_mem.mp hv
  rw [show I = Ideal.span {g} from rfl,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_succ] at hd
  obtain ⟨b,hb⟩ := hd
  have hi : g ∣ 1 := ⟨b,mul_left_cancel₀ (pow_ne_zero n hg) (by rw [mul_one,← mul_assoc]; exact hb)⟩
  exact hm.isPrime.one_notMem (Ideal.mem_span_singleton.mpr hi)

theorem field_iff {g : (O a)} (hg : g ≠ 0) (hm : (ideal g).IsMaximal) (x : (O a)) :
    FieldSquare (ideal g) x ↔ LocalSquare (ideal g) x := by
  let I := ideal g
  let f := algebraMap (O a) (completeAt I)
  let J := I.map f
  have hfg := I.fg_of_isNoetherianRing
  let _ : I.IsMaximal := hm
  let _ : J.IsMaximal := AdicCompletion.isMaximal_map_of_le I I le_rfl hfg
  let _ : IsAdicComplete J (completeAt I) := AdicCompletion.isAdicComplete_self I hfg
  let _ := completion_domain hg hm
  exact fraction_iff (total_dvd (f g) J ((Ideal.map_span f {g}).trans (congrArg Ideal.span (by rw [Set.image_singleton])))) (f x)


structure Place (a : Side) where
  g : O a
  prime : Prime g

namespace Place
variable (v : Place a)

abbrev Ring := completeAt (ideal v.g)
abbrev L := FractionRing v.Ring

instance domain : IsDomain v.Ring := completion_domain v.prime.ne_zero (maximal v.prime)

def incl : O a →+* v.L := (algebraMap v.Ring v.L).comp (algebraMap (O a) v.Ring)

theorem inj : Function.Injective v.incl := by
  apply Function.Injective.comp (IsFractionRing.injective v.Ring v.L)
  apply (injective_iff_map_eq_zero (algebraMap (O a) v.Ring)).mpr
  intro x hx
  by_contra h
  obtain ⟨n,hn⟩ := FiniteMultiplicity.of_not_isUnit v.prime.not_isUnit h
  apply hn
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← AdicCompletion.evalₐ_of]
  change AdicCompletion.evalₐ (ideal v.g) _ (algebraMap (O a) v.Ring x) = 0
  rw [hx,map_zero]

def embed : K a →+* v.L := IsFractionRing.lift v.inj

theorem embed_int (x : O a) : v.embed (x : K a) = v.incl x :=
  IsFractionRing.lift_algebraMap v.inj x

theorem square_int (x : O a) : IsSquare (v.embed (x : K a)) ↔ LocalSquare (ideal v.g) x := by
  rw [embed_int]
  exact field_iff v.prime.ne_zero (maximal v.prime) x

end Place

end
end Seven.Descent.Global
