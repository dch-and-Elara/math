import Tower.PairingSeedData

namespace Seven.Tower.Pairing
open Polynomial
noncomputable section

section Units
variable {p : ℕ} [Fact p.Prime]

/-- A rational parameter lands in the unit group of the local valuation ring. -/
def PadicUnit (p : ℕ) [Fact p.Prime] (q : ℚ) : Prop :=
  ∃ u : ℤ_[p]ˣ, ((u : ℤ_[p]) : ℚ_[p]) = algebraMap ℚ ℚ_[p] q

theorem PadicUnit.natCast {n : ℕ} (h : ¬ p ∣ n) : PadicUnit p (n : ℚ) := by
  have hu : IsUnit (n : ℤ_[p]) := unit_of_residue (by
    rw [map_natCast]
    exact mt (ZMod.natCast_eq_zero_iff n p).mp h)
  refine ⟨hu.unit,?_⟩
  rw [IsUnit.unit_spec]
  simp

theorem PadicUnit.one : PadicUnit p 1 := ⟨1,by simp⟩

theorem PadicUnit.mul {a b : ℚ} (ha : PadicUnit p a) (hb : PadicUnit p b) : PadicUnit p (a*b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u*v,by rw [Units.val_mul,PadicInt.coe_mul,hu,hv,map_mul]⟩

theorem PadicUnit.neg {a : ℚ} (ha : PadicUnit p a) : PadicUnit p (-a) := by
  obtain ⟨u,hu⟩ := ha
  exact ⟨-u,by rw [Units.val_neg,PadicInt.coe_neg,hu,map_neg]⟩

theorem PadicUnit.inv {a : ℚ} (ha : PadicUnit p a) : PadicUnit p a⁻¹ := by
  obtain ⟨u,hu⟩ := ha
  refine ⟨u⁻¹,?_⟩
  have hm := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) u.inv_val
  simp only [PadicInt.coe_mul,PadicInt.coe_one,hu] at hm
  rw [map_inv₀]
  exact eq_inv_of_mul_eq_one_left hm

theorem PadicUnit.div {a b : ℚ} (ha : PadicUnit p a) (hb : PadicUnit p b) : PadicUnit p (a/b) :=
  div_eq_mul_inv a b ▸ ha.mul hb.inv

private theorem residue_of_unit (u : ℤ_[p]ˣ) : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 :=
  (u.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ne_zero

private theorem lift_square_unit (p : ℕ) [Fact p.Prime] (h₂ : p ≠ 2) (u : ℤ_[p]ˣ)
    (hs : IsSquare (PadicInt.toZMod (u : ℤ_[p]))) : IsSquare ((u : ℤ_[p]) : ℚ_[p]) :=
  square_unit (n:=0) (residue_digit (u : ℤ_[p]) rfl (residue_of_unit u)) hs h₂

/-- Two nonsplit unit characters at an odd local place have square product. -/
theorem units_split_or_product_square (p : ℕ) [Fact p.Prime] (h₂ : p ≠ 2)
    (a b : ℤ_[p]ˣ) :
    IsSquare ((a : ℤ_[p]) : ℚ_[p]) ∨ IsSquare ((b : ℤ_[p]) : ℚ_[p]) ∨
      IsSquare (((a : ℤ_[p]) : ℚ_[p]) * ((b : ℤ_[p]) : ℚ_[p])) := by
  let A := PadicInt.toZMod (a : ℤ_[p])
  let B := PadicInt.toZMod (b : ℤ_[p])
  have ha : A ≠ 0 := residue_of_unit a
  have hb : B ≠ 0 := residue_of_unit b
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  by_cases hA : IsSquare A
  · exact Or.inl (lift_square_unit p h₂ a hA)
  by_cases hB : IsSquare B
  · exact Or.inr (Or.inl (lift_square_unit p h₂ b hB))
  have hAp := (FiniteField.pow_dichotomy hchar ha).resolve_left
    (fun h => hA ((FiniteField.isSquare_iff hchar ha).mpr h))
  have hBp := (FiniteField.pow_dichotomy hchar hb).resolve_left
    (fun h => hB ((FiniteField.isSquare_iff hchar hb).mpr h))
  have hAB : IsSquare (A*B) := (FiniteField.isSquare_iff hchar (mul_ne_zero ha hb)).mpr (by
    rw [mul_pow,hAp,hBp,neg_mul_neg,one_mul])
  have hLift := lift_square_unit p h₂ (a*b) (by simpa [A,B,Units.val_mul,map_mul] using hAB)
  exact Or.inr (Or.inr (by simpa only [Units.val_mul,PadicInt.coe_mul] using hLift))

end Units

namespace PairSeed

theorem twist_ne (s : PairSeed) : s.twist ≠ 0 := by cases s <;> norm_num [twist]
theorem a_ne (s : PairSeed) : s.a ≠ 0 := by cases s <;> norm_num [a]
theorem b_ne (s : PairSeed) : s.b ≠ 0 := by cases s <;> norm_num [b]

theorem outside_odd (s : PairSeed) {p : ℕ} (ho : ¬p ∣ s.supportProduct) : p ≠ 2 := by
  rintro rfl
  exact ho (by cases s <;> decide)

private theorem outside_factor {s : PairSeed} {p n : ℕ} (ho : ¬p ∣ s.supportProduct)
    (hn : n ∣ s.supportProduct) : ¬p ∣ n := fun h => ho (h.trans hn)

/-- Every parameter of the model and both characters is a unit at every
prime outside the recorded support. The right ordinate correction is a
unit there as well. -/
theorem outside_units (s : PairSeed) {p : ℕ} [Fact p.Prime] (ho : ¬p ∣ s.supportProduct) :
    PadicUnit p s.twist ∧ PadicUnit p s.a ∧ PadicUnit p s.b ∧ PadicUnit p s.scale := by
  have u (n : ℕ) (hn : n ∣ s.supportProduct) : PadicUnit p (n : ℚ) :=
    PadicUnit.natCast (outside_factor ho hn)
  have h13 : PadicUnit p 13 := u 13 (by cases s <;> decide)
  have h19 : PadicUnit p 19 := u 19 (by cases s <;> decide)
  have h79 : PadicUnit p 79 := u 79 (by cases s <;> decide)
  change PadicUnit p s.twist ∧ PadicUnit p s.a ∧ PadicUnit p s.b ∧ PadicUnit p s.scale
  cases s with
  | minus79 => exact ⟨h79.neg,PadicUnit.one.div h13,h79.div h19,PadicUnit.one⟩
  | common85121 =>
    have hq : PadicUnit p 85121 := u 85121 (by decide)
    exact ⟨h19.neg.mul hq,hq,hq,PadicUnit.one⟩
  | positive85121 =>
    have hq : PadicUnit p 85121 := u 85121 (by decide)
    exact ⟨(u 1501 (by decide)).mul hq,h79.neg.mul hq,(u 247 (by decide)).neg.mul hq,
      PadicUnit.one.div h13⟩
  | positive3617 =>
    have hq : PadicUnit p 3617 := u 3617 (by decide)
    exact ⟨(u 1501 (by decide)).mul hq,h79.neg.mul hq,(u 247 (by decide)).neg.mul hq,
      PadicUnit.one.div h13⟩

def reducedLeft {k : Type*} [CommRing k] (s : PairSeed) (x : k) : k :=
  match s with
  | .minus79 => redU2 x
  | _ => redU1 x

def reducedRight {k : Type*} [CommRing k] (s : PairSeed) (x : k) : k :=
  match s with
  | .minus79 => redU4 x
  | .common85121 => redU3 x
  | _ => redU2 x

/-- Smoothness and disjointness on the finite chart after every geometric
specialization outside the support. The leading coefficients of these
abscissa polynomials are 25, 4 or 1. -/
theorem outside_geometry (s : PairSeed) {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [Algebra (ZMod p) k] (ho : ¬p ∣ s.supportProduct) (x : k) :
    (curveF x ≠ 0 ∨ curveDeriv x ≠ 0) ∧
    (s.reducedLeft x ≠ 0 ∨ s.reducedRight x ≠ 0) ∧
    s.reducedLeft (0:k) ≠ 0 ∧ s.reducedRight (0:k) ≠ 0 := by
  obtain ⟨hf,h12,h13,h24,h1,h2,h3,h4⟩ :=
    good_support_residue_extension (p:=p) x (s.outside_reduction_support ho)
  refine ⟨hf,?_⟩
  cases s
  · exact ⟨h24,h2,h4⟩
  · exact ⟨h13,h1,h3⟩
  · exact ⟨h12,h1,h2⟩
  · exact ⟨h12,h1,h2⟩

theorem outside_minus_correction {p : ℕ} [Fact p.Prime] (ho : ¬p ∣ (minus79 : PairSeed).supportProduct) :
    PadicUnit p (32/3) := by
  have hp : p.Prime := Fact.out
  have h32 : ¬p ∣ 32 := by
    rw [show (32:ℕ) = 2^5 by decide]
    exact fun h => outside_factor ho (by decide : 2 ∣ (minus79 : PairSeed).supportProduct) (hp.dvd_of_dvd_pow h)
  exact (PadicUnit.natCast (n:=32) h32).div
    (PadicUnit.natCast (n:=3) (outside_factor ho (by decide)))

theorem outside_positive_cochain (s : PairSeed) {p : ℕ} [Fact p.Prime] (ho : ¬p ∣ s.supportProduct) :
    ∃ z : (QuadraticAlgebra ℤ_[p] 19513 0)ˣ,
      (z : QuadraticAlgebra ℤ_[p] 19513 0).re * 32 = 255 ∧
      (z : QuadraticAlgebra ℤ_[p] 19513 0).im * 32 = 3 ∧
      QuadraticAlgebra.norm (z : QuadraticAlgebra ℤ_[p] 19513 0) = -108 := by
  have h₂ : p ≠ 2 := s.outside_odd ho
  have hp : p.Prime := Fact.out
  have h3 : p ≠ 3 := by rintro rfl; exact ho (by cases s <;> decide)
  apply integral_positive_cochain
  · rw [show (32:ℕ) = 2^5 by decide]
    exact fun h => h₂ ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
  · rw [show (108:ℕ) = 2^2*3^3 by decide,hp.dvd_mul]
    rintro (h|h)
    · exact h₂ ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
    · exact h3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)

#print axioms outside_units
#print axioms outside_geometry
#print axioms outside_positive_cochain
end PairSeed
end
end Seven.Tower.Pairing
