import Descent.GlobalUnits
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas

namespace Seven.Descent.Global

open NumberField
noncomputable section

variable {a : Side} {ps : List ℕ}

structure Valid (ps : List ℕ) : Prop where
  subset : ∀ p ∈ ps, p ∈ support
  nodup : ps.Nodup

def primes (a : Side) (ps : List ℕ) := ps.flatMap (above a)
def generators (a : Side) (ps : List ℕ) := units a ++ primes a ps

theorem prime_entry (hs : Valid ps) {x : O a} (hx : x ∈ primes a ps) :
    Prime x ∧ ∃ p ∈ ps, x ∣ (p : O a) := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hx
  have ht := (packets a (hs.subset p hp)).all x h
  exact ⟨ht.1,p,hp,ht.2⟩

theorem distinct (a : Side) (hs : Valid ps) :
    (primes a ps).Pairwise (fun x y => ¬x ∣ y) := by
  induction ps with
  | nil => simp [primes]
  | cons p ps ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hs.nodup
    have ht : Valid ps := ⟨fun q h => hs.subset q (by simp [h]),hnd⟩
    have hp := hs.subset p (by simp)
    change (above a p ++ primes a ps).Pairwise _
    rw [List.pairwise_append]
    refine ⟨(packets a hp).distinct,ih ht,?_⟩
    intro x hx y hy hd
    obtain ⟨hpx,hxp⟩ := (packets a hp).all x hx
    obtain ⟨_,q,hq,hyq⟩ := prime_entry ht hy
    have cp := (rational_prime hp).coprime_iff_not_dvd.mpr (show ¬p ∣ q by
      rw [Nat.dvd_prime (rational_prime (ht.subset _ hq))]
      rintro (he|rfl)
      · exact (rational_prime hp).ne_one he
      · exact hne hq)
    have hc : IsCoprime (p : O a) (q : O a) := by
      simpa only [map_natCast] using cp.isCoprime.map (Int.castRingHom (O a))
    exact hpx.not_isUnit (hc.isUnit_of_dvd' hxp (hd.trans hyq))

theorem integral_square {x : O a} (h : image x = 1) : IsSquare x := by
  obtain ⟨y,hy⟩ := (cl_eq (x : K a)).mp h
  have hi : IsIntegral ℤ (y^2) := by rw [sq,← hy]; exact x.property
  exact ⟨⟨y,IsIntegral.of_pow (by decide : 0 < 2) hi⟩,RingOfIntegers.ext hy⟩

theorem avoids {g : O a} (hg : Prime g) {xs : List (O a)} (h : ∀ x ∈ xs, ¬g ∣ x)
    {x : O a} (hx : x ∈ products xs) : ¬g ∣ x := by
  induction xs generalizing x with
  | nil =>
    simp [products] at hx
    exact hx.symm ▸ (mt isUnit_of_dvd_one hg.not_isUnit)
  | cons u xs ih =>
    have ht {v : O a} (hv : v ∈ products xs) := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hv
    rcases List.mem_append.mp hx with h'|h'
    · exact ht h'
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
      exact fun hd => (hg.dvd_or_dvd hd).elim (h u (by simp)) (ht hy)

theorem free_with_primes (gs : List (O a)) (hp : ∀ x ∈ gs, Prime x)
    (hd : gs.Pairwise (fun x y => ¬x ∣ y)) : Free ((gs ++ units a).map image) := by
  induction gs with
  | nil => exact free_units a
  | cons x gs ih =>
    have hx := hp x (by simp)
    have ht := fun y (hy : y ∈ gs) => hp y (List.mem_cons_of_mem _ hy)
    obtain ⟨hn,hg⟩ := List.pairwise_cons.mp hd
    refine ⟨?_,ih ht hg⟩
    intro h
    have h0 (y : O a) (hy : y ∈ gs ++ units a) : ¬ x ∣ y := by
      rcases List.mem_append.mp hy with h|h
      · exact hn _ h
      · exact fun he => hx.not_isUnit (isUnit_of_dvd_unit he (units_ok a _ h))
    obtain ⟨y,hy,hy0,he⟩ := prod_lift (fun y hm h' => h0 y hm (h' ▸ dvd_zero _)) h
    have hu := avoids hx h0 hy
    have heq : image (x*y) = 1 := by rw [img_mul hx.ne_zero hy0,he,sq_id]
    obtain ⟨z,hz⟩ := integral_square heq
    obtain ⟨t,rfl⟩ := (hx.dvd_or_dvd (show x ∣ z*z from hz ▸ dvd_mul_right _ _)).elim id id
    exact hu ⟨t*t,mul_left_cancel₀ hx.ne_zero (hz.trans (by ring))⟩

def Outside (ps : List ℕ) (g : O a) := ∀ p ∈ ps, ¬g ∣ (p : O a)

/-- A squareclass with even valuations away from the indicated rational primes.
Any field class has an integral representative by clearing square denominators. -/
def Supported (ps : List ℕ) (c : Sq (K a)) :=
  ∃ x : O a, x ≠ 0 ∧ image x = c ∧
    ∀ g : O a, Prime g → Outside ps g → Even (multiplicity g x)

theorem gen_ne (hs : Valid ps) {x : O a} (hx : x ∈ generators a ps) : x ≠ 0 :=
  (List.mem_append.mp hx).elim (fun h => (units_ok a x h).ne_zero)
    (fun h => (prime_entry hs h).1.ne_zero)

theorem supported_of_mem (hs : Valid ps) {c : Sq (K a)}
    (hc : c ∈ products ((generators a ps).map image)) : Supported ps c := by
  obtain ⟨x,hx,hne,he⟩ := prod_lift (fun _ => gen_ne hs) hc
  refine ⟨x,hne,he,fun g hg ho => ?_⟩
  have h0 : ¬g ∣ x := by
    apply avoids hg _ hx
    intro t ht hd
    rcases List.mem_append.mp ht with hu|hp
    · exact hg.not_isUnit (isUnit_of_dvd_unit hd (units_ok _ _ hu))
    obtain ⟨_,p,hp,hd'⟩ := prime_entry hs hp
    exact ho p hp (hd.trans hd')
  rw [multiplicity_eq_zero_of_not_dvd h0]
  exact ⟨0,rfl⟩

theorem unit_mem {x : O a} (ps : List ℕ) (hx : IsUnit x) :
    image x ∈ products ((generators a ps).map image) := by
  obtain ⟨u,rfl⟩ := hx
  rw [generators,List.map_append,products_append]
  exact ⟨_,(unit_range _ _).mpr ⟨u,unitMap_eq _⟩,1,one_mem_products _,(mul_one _).symm⟩

theorem mem_of_supported (hs : Valid ps) {c : Sq (K a)} (hc : Supported ps c) :
    c ∈ products ((generators a ps).map image) := by
  let _ := pid a
  obtain ⟨x,hx,rfl,hv⟩ := hc
  induction x using (wellFounded_dvdNotUnit (α := O a)).induction with
  | h x ih =>
    by_cases hu : IsUnit x
    · exact unit_mem ps hu
    obtain ⟨g,hir,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hx
    have hg := UniqueFactorizationMonoid.irreducible_iff_prime.mp hir
    have step (t : O a) (ht : ¬ IsUnit t) (htd : t ∣ x)
        (hte : ∀ q : O a, Prime q → Outside ps q → Even (multiplicity q t))
        (htm : image t ∈ products ((generators a ps).map image)) :
        image x ∈ products ((generators a ps).map image) := by
      obtain ⟨b,rfl⟩ := htd
      have hb := right_ne_zero_of_mul hx
      have hind := ih b ⟨hb,t,ht,mul_comm t b⟩ hb
      rw [img_mul (left_ne_zero_of_mul hx) hb]
      apply products_mul htm
      apply hind
      intro q hq ho
      have h := hv q hq ho
      rw [multiplicity_mul hq (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hx),
        Nat.even_add] at h
      exact h.mp (hte q hq ho)
    by_cases ho : Outside ps g
    · have h2 : g^2 ∣ x := by
        obtain ⟨v,hv⟩ := hv g hg ho
        have hm : multiplicity g x ≠ 0 :=
          mt (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hg.not_isUnit hx)).mp
            (not_not.mpr hd)
        exact (pow_dvd_pow g (show 2 ≤ multiplicity g x by omega)).trans (pow_multiplicity_dvd _ _)
      apply step (g^2) (fun h => hg.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self g (by decide : 2 ≠ 0)) h)) h2
      · intro q hq _
        rw [multiplicity_pow hq,two_mul]
        exact ⟨_,rfl⟩
      · rw [sq,img_mul hg.ne_zero hg.ne_zero,sq_id]
        exact one_mem_products _
    · unfold Outside at ho
      push Not at ho
      obtain ⟨p,hp,hgp⟩ := ho
      apply step g hg.not_isUnit hd
      · intro q _ h
        rw [multiplicity_eq_zero_of_not_dvd (show ¬q ∣ g from fun he => h p hp (he.trans hgp))]
        exact ⟨0,rfl⟩
      obtain ⟨y,hy,he⟩ := (above_iff (hs.subset p hp) (ideal g)).mp
        ⟨(maximal hg).isPrime,Ideal.mem_span_singleton.mpr hgp⟩
      obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
      rw [← hu,img_mul ((packets a (hs.subset p hp)).all y hy).1.ne_zero u.ne_zero]
      exact products_mul (mem_products (List.mem_map.mpr ⟨y,List.mem_append_right _
        (List.mem_flatMap.mpr ⟨p,hp,hy⟩),rfl⟩)) (unit_mem _ u.isUnit)

end
end Seven.Descent.Global
