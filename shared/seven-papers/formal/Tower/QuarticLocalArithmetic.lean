import Tower.NormInertUnit
import Tower.UniformFreshFactors
import Tower.UniformBranchSigns

namespace Seven.Tower.Norm.QuarticLocal
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Polynomial
noncomputable section

/-- The same completion as the inert Uniform factor, using only primality
in the original ring of integers. -/
def factor {p : ℕ} (h : Prime (p : O .J)) : FreshFactor .J p where
  place := ⟨p,h⟩
  divides := dvd_refl _
  uniformizer := by
    simpa only [map_natCast] using completionGenerator (⟨p,h⟩ : Place .J)

variable {p : ℕ} (h : Prime (p : O .J))

abbrev F := (factor h).place.L
abbrev integers := (factor h).place.Ring
abbrev residue := (factor h).k

instance : CharZero (F h) :=
  charZero_of_injective_ringHom (factor h).place.embed.injective

local instance : (ideal (factor h).place.g).IsMaximal := maximal h
local instance : Field (residue h) := Ideal.Quotient.field _

def root : F h := (factor h).place.embed (Global.theta .J)

theorem root_ne_zero : root h ≠ 0 :=
  (map_ne_zero_iff _ (factor h).place.embed.injective).mpr (theta_ne_zero .J)

theorem root_integral :
    root h = algebraMap (integers h) (F h) (intoRing (factor h).place (thetaInt .J)) := by
  rw [root,← thetaInt_val,Place.embed_int]
  rfl

theorem root_polynomial :
    monicQuartic .J (1 : F h) (root h) = 0 := by
  have H := congrArg (factor h).place.embed (monic_factor_root .J 1)
  rw [monicQuartic_map,map_one,map_mul,map_one,one_mul,map_zero] at H
  exact H

theorem unique_prime (I : Ideal (O .J)) (prime : I.IsPrime) (mem : (p : O .J) ∈ I) :
    I = ideal (factor h).place.g :=
  ((maximal h).eq_of_le prime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr mem)).symm

theorem completionIdeal_eq_span_p :
    completionIdeal (factor h).place = Ideal.span {(p : integers h)} := by
  rw [completionIdeal_span]
  change Ideal.span {intoRing (factor h).place (p : O .J)} = _
  rw [map_natCast]

private theorem norm_p : Algebra.norm ℤ (p : O .J) = (p : ℤ)^4 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
  change Algebra.norm ℚ (algebraMap (O .J) (K .J) (p : O .J)) = _
  rw [map_natCast,Algebra.norm_natCast,degree]

theorem residue_card : Nat.card (residue h) = p^4 := by
  change Nat.card (O .J ⧸ ideal (p : O .J)) = _
  rw [cardinal]
  rw [norm_p,← Nat.cast_pow,Int.natAbs_natCast]

section
variable [Fact p.Prime]

private def primeField : ZMod p →+* residue h := by
  have hz : (p : residue h) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (ideal (factor h).place.g))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let _ : CharP (residue h) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
  exact ZMod.castHom (dvd_refl p) _

private theorem int_not_mem (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    (u : O .J) ∉ ideal (factor h).place.g := by
  intro hm
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have he : primeField h (u : ZMod p) = 0 := by
    simpa only [map_intCast] using hz
  exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp
    ((primeField h).injective (he.trans (map_zero _).symm)))

theorem unitSquare (odd : p ≠ 2) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    IsSquare (u : F h) := by
  have hs : SquareAt (ideal (factor h).place.g) (u : O .J) := by
    change IsSquare (Ideal.Quotient.mk _ (u : O .J))
    simpa only [map_intCast] using
      quartic_residue_square ((Fact.out : p.Prime).odd_of_ne_two odd)
        (primeField h) (residue_card h) (u : ZMod p)
  have sq := (local_square_iff ((factor h).odd odd) (int_not_mem h u hu)).mpr hs
  have lifted := ((factor h).place.square_int (u : O .J)).mpr sq
  have castK : ((u : O .J) : K .J) = (u : K .J) := map_intCast (algebraMap _ _) u
  rw [castK,map_intCast] at lifted
  exact lifted

end

private theorem root_not_mem (good : ¬ p ∣ 2*3*11*71) :
    thetaInt .J ∉ ideal (factor h).place.g := by
  intro hm
  have hd := map_dvd (Algebra.norm ℤ) (Ideal.mem_span_singleton.mp hm)
  have hn : Algebra.norm ℤ (thetaInt .J) = -71 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,thetaInt_norm]
    norm_num
  change Algebra.norm ℤ (p : O .J) ∣ _ at hd
  rw [norm_p,hn] at hd
  have hd' : (p : ℤ) ∣ 71 :=
    Int.dvd_neg.mp ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans hd)
  exact good ((Int.natCast_dvd_natCast.mp hd').trans (dvd_mul_left _ _))

open Classical in
/-- The integer exponent in the DVR's unit-times-uniformizer decomposition.
The value at zero is unused. -/
def valuation (x : F h) : ℤ :=
  if hx : x = 0 then 0 else
    (normalize (K := F h) (factor h).uniformizer (Units.mk0 x hx)).2.toAdd

theorem valuation_mul (a b : F h) (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation h (a*b) = valuation h a + valuation h b := by
  have he : Units.mk0 (a*b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb :=
    Units.ext rfl
  simp only [valuation,dite_eq_right ha,dite_eq_right hb,dite_eq_right (mul_ne_zero ha hb),
    he,map_mul,Prod.snd_mul]
  rfl

private theorem valuation_assemble (u : (integers h)ˣ) (n : ℤ) :
    valuation h (algebraMap (integers h) (F h) u.val * (p : F h)^n) = n := by
  let π := (factor h).uniformizer
  let y := assemble (K := F h) π (u,Multiplicative.ofAdd n)
  have eq : ↑y = algebraMap (integers h) (F h) u.val * (p : F h)^n := by
    rw [assemble_eq,map_natCast]
  rw [← eq,valuation,dite_eq_right y.ne_zero,show Units.mk0 y.val y.ne_zero = y from Units.ext rfl]
  change (Uniform.normalize (K := F h) π y).2.toAdd = n
  rw [Uniform.normalize_apply]
  rfl

theorem valuation_root (good : ¬ p ∣ 2*3*11*71) : valuation h (root h) = 0 := by
  obtain ⟨u,hu⟩ := completion_unit (root_not_mem h good)
  rw [root_integral,← hu]
  simpa only [zpow_zero,mul_one] using valuation_assemble h u 0

private theorem valuation_int_unit [Fact p.Prime] (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    valuation h (u : F h) = 0 := by
  obtain ⟨v,hv⟩ := completion_unit (int_not_mem h u hu)
  simpa only [hv,map_intCast,zpow_zero,mul_one] using valuation_assemble h v 0

theorem valuation_p : valuation h (p : F h) = 1 := by
  simpa only [Units.val_one,map_one,one_mul,zpow_one] using
    valuation_assemble h 1 1

theorem valuation_int [Fact p.Prime] (u : ℤ) (hu : (p : ℤ) ∣ u) (hu2 : ¬ (p : ℤ)^2 ∣ u) :
    valuation h (u : F h) = 1 := by
  obtain ⟨m,rfl⟩ := hu
  have hm : ¬ (p : ℤ) ∣ m := by
    rintro ⟨v,rfl⟩
    exact hu2 ⟨v,by rw [pow_two,mul_assoc]⟩
  have hm0 : m ≠ 0 := fun he => hm (he ▸ dvd_zero _)
  rw [Int.cast_mul,Int.cast_natCast,
    valuation_mul h _ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (Int.cast_ne_zero.mpr hm0),valuation_p,valuation_int_unit h m hm,add_zero]

#print axioms residue_card
#print axioms unitSquare
#print axioms valuation_root
#print axioms valuation_int

end
end Seven.Tower.Norm.QuarticLocal
