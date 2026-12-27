import Descent.FirstPairOrder
import Mathlib.RingTheory.Localization.FractionRing

namespace Seven.Descent.FirstPair

noncomputable section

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

def FieldSquare (I : Ideal O) (x : O) :=
  IsSquare (algebraMap (completeAt I) (FractionRing (completeAt I))
    (algebraMap O (completeAt I) x))

theorem completion_domain {g : O} (hg : g ≠ 0) (hm : (principal g).IsMaximal) :
    IsDomain (completeAt (principal g)) := by
  let I := principal g
  let f := algebraMap O (completeAt I)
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

theorem field_iff {g : O} (hg : g ≠ 0) (hm : (principal g).IsMaximal) (x : O) :
    FieldSquare (principal g) x ↔ LocalSquare (principal g) x := by
  let I := principal g
  let f := algebraMap O (completeAt I)
  let J := I.map f
  have hfg := I.fg_of_isNoetherianRing
  let _ : I.IsMaximal := hm
  let _ : J.IsMaximal := AdicCompletion.isMaximal_map_of_le I I le_rfl hfg
  let _ : IsAdicComplete J (completeAt I) := AdicCompletion.isAdicComplete_self I hfg
  let _ := completion_domain hg hm
  exact fraction_iff (total_dvd (f g) J ((Ideal.map_span f {g}).trans (congrArg Ideal.span (by rw [Set.image_singleton])))) (f x)

end
end Seven.Descent.FirstPair
