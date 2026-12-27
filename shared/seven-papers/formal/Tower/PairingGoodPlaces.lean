import Tower.PairingEntries

/-! Uniform reduction certificates. They apply at every prime outside the
displayed support, with no search bound. -/
namespace Seven.Tower.Pairing
open Seed Polynomial
noncomputable section

def curveF {k : Type*} [CommRing k] (x : k) :=
  x*(x^4-60*x^3+798*x^2-3852*x+297)

def curveDeriv {k : Type*} [CommRing k] (x : k) :=
  5*x^4-240*x^3+2394*x^2-7704*x+297

theorem curve_bezout {k : Type*} [CommRing k] (x : k) :
    (-70964425*x^3+3403483935*x^2-33842726235*x+107991820773)*curveF x +
    (14192885*x^4-851011407*x^3+11292173823*x^2-54221105637*x+2072936448)*
      curveDeriv x = (2: k)^15*3^7*11^2*71 := by
  unfold curveF curveDeriv
  ring

def redU1 {k : Type*} [CommRing k] (x : k) := 25*x^2-114*x+9
def redU2 {k : Type*} [CommRing k] (x : k) := 4*x^2-105*x+9
def redU3 {k : Type*} [CommRing k] (x : k) := x^2-22*x-11
def redU4 {k : Type*} [CommRing k] (x : k) := x^2-30*x-3

theorem cross_bezout {k : Type*} [CommRing k] (x : k) :
    (964*x-25221)*redU1 x+(26949-6025*x)*redU2 x = (2:k)^6*3^5 ∧
    (2469-109*x)*redU1 x+(2725*x-14201)*redU3 x = (2:k)^8*17*41 ∧
    (157-5*x)*redU2 x+(20*x-553)*redU4 x = (2:k)^10*3 := by
  unfold redU1 redU2 redU3 redU4
  constructor
  · ring
  · constructor <;> ring

theorem good_reduced_support {k : Type*} [Field k] (x : k)
    (h : (2*3*5*11*17*41*71 : k) ≠ 0) :
    (curveF x ≠ 0 ∨ curveDeriv x ≠ 0) ∧
    (redU1 x ≠ 0 ∨ redU2 x ≠ 0) ∧
    (redU1 x ≠ 0 ∨ redU3 x ≠ 0) ∧
    (redU2 x ≠ 0 ∨ redU4 x ≠ 0) ∧
    redU1 (0:k) ≠ 0 ∧ redU2 (0:k) ≠ 0 ∧ redU3 (0:k) ≠ 0 ∧ redU4 (0:k) ≠ 0 := by
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h2,h3⟩,_⟩,h11⟩,h17⟩,h41⟩,h71⟩ := h
  obtain ⟨h12,h13,h24⟩ := cross_bezout x
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have e := curve_bezout x
    simp [h.1,h.2,h2,h3,h11,h71] at e
  · by_contra! h
    simp [h.1,h.2,h2,h3] at h12
  · by_contra! h
    simp [h.1,h.2,h2,h17,h41] at h13
  · by_contra! h
    simp [h.1,h.2,h2,h3] at h24
  · simpa [redU1,show (9:k)=3^2 by ring] using pow_ne_zero 2 h3
  · simpa [redU2,show (9:k)=3^2 by ring] using pow_ne_zero 2 h3
  · simpa [redU3] using h11
  · simpa [redU4] using h3

theorem good_support_all_primes {p : ℕ} [Fact p.Prime] (x : ZMod p)
    (hp : ¬ p ∣ 2*3*5*11*17*41*71) :
    (curveF x ≠ 0 ∨ curveDeriv x ≠ 0) ∧
    (redU1 x ≠ 0 ∨ redU2 x ≠ 0) ∧
    (redU1 x ≠ 0 ∨ redU3 x ≠ 0) ∧
    (redU2 x ≠ 0 ∨ redU4 x ≠ 0) ∧
    redU1 (0:ZMod p) ≠ 0 ∧ redU2 (0:ZMod p) ≠ 0 ∧
    redU3 (0:ZMod p) ≠ 0 ∧ redU4 (0:ZMod p) ≠ 0 := by
  apply good_reduced_support
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    (mt (ZMod.natCast_eq_zero_iff (2*3*5*11*17*41*71) p).mp hp)

/-- Disjointness and the smoothness criterion hold on geometric points,
including points that are not rational over the residue field. -/
theorem good_support_residue_extension {p : ℕ} [Fact p.Prime] {E : Type*}
    [Field E] [Algebra (ZMod p) E] (x : E) (hp : ¬ p ∣ 2*3*5*11*17*41*71) :
    (curveF x ≠ 0 ∨ curveDeriv x ≠ 0) ∧
    (redU1 x ≠ 0 ∨ redU2 x ≠ 0) ∧
    (redU1 x ≠ 0 ∨ redU3 x ≠ 0) ∧
    (redU2 x ≠ 0 ∨ redU4 x ≠ 0) ∧
    redU1 (0:E) ≠ 0 ∧ redU2 (0:E) ≠ 0 ∧ redU3 (0:E) ≠ 0 ∧ redU4 (0:E) ≠ 0 := by
  apply good_reduced_support
  have h : ((2*3*5*11*17*41*71 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff (2*3*5*11*17*41*71) p).mp hp
  have e : (algebraMap (ZMod p) E) ((2*3*5*11*17*41*71 : ℕ) : ZMod p) ≠ 0 :=
    fun he => h ((algebraMap (ZMod p) E).injective (he.trans (map_zero _).symm))
  rw [map_natCast] at e
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using e

/-- Once the local cocycle has a unit representative, vanishing is uniform in
the odd prime, including the case in which the unit character splits. -/
theorem good_unit_norm {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (d u : ℤ_[p]) (hd : IsUnit d) (hu : IsUnit u) :
    QNorm (d : ℚ_[p]) (u : ℚ_[p]) := by
  have nz (z : ℤ_[p]) (hz : IsUnit z) : PadicInt.toZMod z ≠ 0 := by
    rw [Ne, toZMod_eq_zero, PadicInt.isUnit_iff.mp hz]
    exact lt_irrefl _
  exact norm_even_digit (n:=0) (nz d hd) (residue_digit u rfl (nz u hu)) hp

private theorem unit_natCast {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n) :
    IsUnit (n : ℤ_[p]) := by
  apply unit_of_residue
  rw [map_natCast]
  exact mt (ZMod.natCast_eq_zero_iff n p).mp hn

/-- At a prime outside 2 and 3 the global cochain for both positive
twists takes values in units of the integral quadratic algebra. -/
theorem integral_positive_cochain {p : ℕ} [Fact p.Prime] (h2 : ¬p ∣ 32) (h3 : ¬p ∣ 108) :
    ∃ z : (QuadraticAlgebra ℤ_[p] 19513 0)ˣ,
      (z : QuadraticAlgebra ℤ_[p] 19513 0).re * 32 = 255 ∧
      (z : QuadraticAlgebra ℤ_[p] 19513 0).im * 32 = 3 ∧
      QuadraticAlgebra.norm (z : QuadraticAlgebra ℤ_[p] 19513 0) = -108 := by
  let u : ℤ_[p]ˣ := (unit_natCast (p:=p) h2).unit
  have hu : (u : ℤ_[p]) = 32 := IsUnit.unit_spec _
  have hi : (↑(u⁻¹) : ℤ_[p])*32 = 1 := hu ▸ u.inv_val
  let z : QuadraticAlgebra ℤ_[p] 19513 0 := ⟨255 * ↑(u⁻¹),3 * ↑(u⁻¹)⟩
  have hre : z.re * 32 = 255 := by
    change (255 * (↑(u⁻¹) : ℤ_[p]))*32 = 255
    rw [mul_assoc,hi,mul_one]
  have him : z.im * 32 = 3 := by
    change (3 * (↑(u⁻¹) : ℤ_[p]))*32 = 3
    rw [mul_assoc,hi,mul_one]
  have h32 : (32:ℤ_[p]) ≠ 0 := by rw [← hu]; exact u.ne_zero
  have hn : QuadraticAlgebra.norm z = -108 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h32)
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
    calc
      _ = (z.re * 32)^2 - 19513*(z.im * 32)^2 := by ring
      _ = _ := by rw [hre,him]; norm_num
  have hz : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (by rw [hn]; exact (unit_natCast (p:=p) h3).neg)
  exact ⟨hz.unit,by rw [IsUnit.unit_spec]; exact ⟨hre,him,hn⟩⟩

#print axioms good_support_all_primes
#print axioms good_support_residue_extension
#print axioms good_unit_norm
#print axioms integral_positive_cochain
end
end Seven.Tower.Pairing
