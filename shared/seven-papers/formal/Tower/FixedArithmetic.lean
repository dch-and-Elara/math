import Tower.PrimeSystem
import Descent.GlobalOutside
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace Seven.Tower.FixedField

open NumberField Seven.Descent Seven.Descent.FirstPair Seven.Tower.SignAction
open Seven.Tower.Primes.Data
noncomputable section

abbrev FieldInClosure := IntermediateField ℚ L
abbrev IntClosure := SignAction.O

local instance (E : FieldInClosure) [FiniteDimensional ℚ E] : NumberField E :=
  NumberField.of_module_finite ℚ E

def oldSupport : List ℕ := [2,3,11,71,79,19,85121]
def modulus : ℕ := 8*3*11*71*19*79*85121
def NewPrime (p : ℕ) : Prop := p = 797 ∨ p = 1181 ∨ 85121 < p

theorem valid_oldSupport : Global.Valid oldSupport := by
  refine ⟨?_,by decide⟩
  intro p hp
  simp only [oldSupport,Global.support,List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
  tauto

theorem fresh {p : ℕ} (h : NewPrime p) : p ∉ oldSupport := by
  unfold NewPrime at h
  simp only [oldSupport,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem new_odd {p : ℕ} (h : NewPrime p) : p ≠ 2 := by
  unfold NewPrime at h
  omega

theorem modulus_pos : 0 < modulus := by decide
theorem eight_dvd_modulus : 8 ∣ modulus := by decide
theorem nineteen_dvd_modulus : 19 ∣ modulus := by decide

private theorem prime_dvd_list {p : ℕ} (hp : p.Prime) (xs : List ℕ) :
    p ∣ xs.prod → ∃ q ∈ xs, p ∣ q := by
  induction xs with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    rw [List.prod_cons,hp.dvd_mul]
    rintro (h|h)
    · exact ⟨q,by simp,h⟩
    · obtain ⟨r,hr,hd⟩ := ih h
      exact ⟨r,by simp [hr],hd⟩

theorem prime_not_dvd_modulus {p : ℕ} (hp : p.Prime) (h : NewPrime p) : ¬ p ∣ modulus := by
  have he : modulus = 4 * oldSupport.prod := by decide
  rw [he,hp.dvd_mul,not_or,show (4:ℕ) = 2^2 by decide]
  refine ⟨fun hd => new_odd h ((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow hd) |>.resolve_left hp.ne_one),?_⟩
  intro hd
  obtain ⟨q,hq,hpq⟩ := prime_dvd_list hp _ hd
  have he := ((Nat.dvd_prime (Global.rational_prime (valid_oldSupport.subset _ hq))).mp hpq).resolve_left hp.ne_one
  exact fresh h (he ▸ hq)

def Unramified (E : FieldInClosure) (p : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 E), I.IsPrime → (p : 𝓞 E) ∈ I → (p : 𝓞 E) ∉ I^2

set_option linter.deprecated false in
theorem unramified_of_discr {E : FieldInClosure} [FiniteDimensional ℚ E] {p : ℕ}
    (hp : p.Prime) (h : ¬ (p : ℤ) ∣ discr E) : Unramified E p := by
  intro I hi hov
  let _ : I.IsPrime := hi
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp' := Nat.prime_iff_prime_int.mp hp
  have over' : (algebraMap ℤ (𝓞 E)) (p:ℤ) ∈ I := by simpa using hov
  have : I.LiesOver J := (Ideal.liesOver_span_iff hi.ne_top hp').mpr over'
  have hmap : J.map (algebraMap ℤ (𝓞 E)) ≤ I :=
    Ideal.map_le_iff_le_comap.mpr Ideal.LiesOver.over.le
  have : Algebra.IsUnramifiedAt ℤ I :=
    (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) hp').mp h I hi (by simpa using hov)
  have he : Ideal.ramificationIdx' J I = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx J I
      (mt Ideal.span_singleton_eq_bot.mp hp'.ne_zero)]
    exact Ideal.ramificationIdx_eq_one I ℤ
  intro hc
  apply (Ideal.ramificationIdx'_ne_one_iff hmap).mpr _ he
  change (Ideal.span {(p:ℤ)}).map (algebraMap ℤ (𝓞 E)) ≤ I^2
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
  simpa using hc

def incl : K →ₐ[ℚ] L := IsAlgClosed.lift

instance range_finite (ι : K →ₐ[ℚ] L) : FiniteDimensional ℚ ι.fieldRange :=
  (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional

theorem base_unramified (ι : K →ₐ[ℚ] L) {p : ℕ} (hp : p.Prime) (h : NewPrime p) :
    Unramified ι.fieldRange p := by
  apply unramified_of_discr hp
  rw [← discr_eq_discr_of_algEquiv K (AlgEquiv.ofInjectiveField ι)]
  obtain ⟨n,hn⟩ := Global.index_square .B
  change -10224 = n^2 * discr K at hn
  intro hd
  have he : (p:ℤ) ∣ ((modulus:ℤ)^2) :=
    (hd.trans (dvd_mul_left _ _)).trans (hn ▸ (by decide : (-10224:ℤ) ∣ (modulus:ℤ)^2))
  apply prime_not_dvd_modulus hp h
  exact Int.natCast_dvd_natCast.mp
    ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow he)

theorem norm_nat (q : ℕ) : Algebra.norm ℤ (q : 𝓞 K) = (q:ℤ)^4 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
  change Algebra.norm ℚ (algebraMap (𝓞 K) K (q : 𝓞 K)) = (q:ℚ)^4
  rw [map_natCast,Algebra.norm_natCast,field_degree]

theorem generator_norm_unit {ps : List ℕ} (hs : Global.Valid ps)
    {p : ℕ} (hp : p.Prime) (hf : p ∉ ps) {x : 𝓞 K} (hx : x ∈ Global.generators .B ps) :
    ¬ (p:ℤ) ∣ Algebra.norm ℤ x := by
  intro hd
  rcases List.mem_append.mp hx with hu | hg
  · exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_of_dvd_unit hd ((Global.units_ok _ _ hu).map (Algebra.norm ℤ)))
  obtain ⟨_,q,hq,hdq⟩ := Global.prime_entry hs hg
  have hn := hd.trans (map_dvd (Algebra.norm ℤ) hdq)
  change (p:ℤ) ∣ Algebra.norm ℤ (q:𝓞 K) at hn
  rw [norm_nat,← Nat.cast_pow,Int.natCast_dvd_natCast] at hn
  exact hf (((Nat.dvd_prime (Global.rational_prime (hs.subset _ hq))).mp
    (hp.dvd_of_dvd_pow hn)).resolve_left hp.ne_one ▸ hq)

def radicands : List (𝓞 K) := theta :: Global.generators .B oldSupport

theorem radicand_norm_unit {p : ℕ} (hp : p.Prime) (h : NewPrime p) {x : 𝓞 K}
    (hx : x ∈ radicands) : ¬ (p:ℤ) ∣ Algebra.norm ℤ x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · have he : Algebra.norm ℤ theta = 297 := by
      apply Int.cast_injective (α := ℚ)
      rw [Algebra.coe_norm_int,norm_theta]
      norm_num
    rw [he]
    intro hd
    have := Int.le_of_dvd (by decide : (0:ℤ) < 297) hd
    unfold NewPrime at h
    omega
  · exact generator_norm_unit valid_oldSupport hp (fresh h) hx

theorem generator_subset {ps : List ℕ} (h : ps ⊆ oldSupport) :
    Global.generators .B ps ⊆ radicands := by
  intro x hx
  apply List.mem_cons_of_mem
  rcases List.mem_append.mp hx with hu | hg
  · exact List.mem_append_left _ hu
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hg
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,h hp,hm⟩)

def embedOld (ι : K →ₐ[ℚ] L) : Global.O .B →+* IntClosure := reduceTo ι

theorem root_of_squareclass (ι : K →ₐ[ℚ] L) {N : FieldInClosure}
    (inside : ∀ x, ι x ∈ N) {ps : List ℕ} (hs : Global.Valid ps)
    (roots : ∀ x ∈ Global.generators .B ps, ∃ r : IntClosure, r.val ∈ N ∧ r^2 = value ι x)
    (x : Global.O .B) (hx : Global.Supported ps (Global.image (a := .B) x)) :
    ∃ r : IntClosure, r.val ∈ N ∧ r^2 = value ι x := by
  by_cases hz : x = 0
  · refine ⟨0,N.zero_mem,?_⟩
    change (0:IntClosure)^2 = embedOld ι x
    rw [hz,map_zero,zero_pow (by decide : 2 ≠ 0)]
  let R := fun y : Global.O .B => ∃ r : IntClosure, r.val ∈ N ∧ r^2 = value ι y
  have closed_prod (ys : List (Global.O .B)) (h : ∀ y ∈ ys, R y) :
      ∀ y ∈ Global.products ys, R y := by
    induction ys with
    | nil =>
      intro y hy
      simp [Global.products] at hy
      refine ⟨1,N.one_mem,?_⟩
      change (1:IntClosure)^2 = embedOld ι y
      rw [hy,map_one,one_pow]
    | cons z zs ih =>
      have ht := ih (fun a ha => h a (by simp [ha]))
      intro y hy
      rcases List.mem_append.mp hy with hm | hm
      · exact ht y hm
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
        obtain ⟨r,hr,er⟩ := h z (by simp)
        obtain ⟨s,hs',es⟩ := ht a ha
        refine ⟨r*s,N.mul_mem hr hs',?_⟩
        change r^2 = embedOld ι z at er
        change s^2 = embedOld ι a at es
        change (r*s)^2 = embedOld ι (z*a)
        rw [mul_pow,er,es,map_mul]
  have hn : ∀ z ∈ Global.generators .B ps, z ≠ 0 := by
    intro z hz
    rcases List.mem_append.mp hz with hu | hp
    · exact (Global.units_ok _ _ hu).ne_zero
    · exact (Global.prime_entry hs hp).1.ne_zero
  obtain ⟨y,hy,hy0,he⟩ := Global.prod_lift hn (Global.mem_of_supported hs hx)
  obtain ⟨r,hr,er⟩ := closed_prod _ roots y hy
  have hv : Global.image (a := .B) (x*y) = 1 := by rw [Global.img_mul (a := .B) hz hy0,he,Global.sq_id]
  obtain ⟨u,hu⟩ := Global.integral_square hv
  let x' : K := x.val
  let y' : K := y.val
  let u' : K := u.val
  have er' : r.val^2 = ι y' := congrArg Subtype.val er
  have hyv : ι y' ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr
    (fun h => hy0 (RingOfIntegers.ext h))
  have eu : u'^2 = x'*y' := (sq _).trans (congrArg Subtype.val hu).symm
  let v := ι u' / r.val
  have ev : v^2 = ι x' := by
    change (ι u' / r.val)^2 = ι x'
    rw [div_pow,er',← map_pow,eu,map_mul,mul_div_cancel_right₀ _ hyv]
  refine ⟨⟨v,IsIntegral.of_pow (n := 2) (by decide) (by rw [ev]; exact inject_integral ι x.property)⟩,
    ?_,Subtype.ext ev⟩
  exact N.div_mem (inside _) hr

end
end Seven.Tower.FixedField
