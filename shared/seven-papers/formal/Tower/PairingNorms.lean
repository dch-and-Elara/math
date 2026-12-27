import Tower.PairingLocal
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.GaloisField

/-! Norm tests on the actual completions.  The obstruction proofs use primitive
pairs in the valuation ring and reduction, including the integral dyadic basis. -/
namespace Seven.Tower.Pairing
open Seed Polynomial
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def QNorm {K : Type*} [Field K] (d c : K) : Prop := ∃ x y : K, c = x^2 - d*y^2

theorem norm_split {K : Type*} [Field K] [CharZero K] {d c : K}
    (hd : d ≠ 0) (hs : IsSquare d) : QNorm d c := by
  obtain ⟨w,hw⟩ := hs
  have hw' : w ≠ 0 := by intro h; simp_all
  refine ⟨(c+1)/2,(c-1)/(2*w),?_⟩
  rw [hw]
  field_simp
  ring

theorem norm_real {d c : ℝ} (hd : d < 0) (hc : c < 0) : ¬ QNorm d c := by
  rintro ⟨x,y,hy⟩
  nlinarith [sq_nonneg x, mul_nonneg (neg_nonneg.mpr hd.le) (sq_nonneg y)]

variable {p : ℕ} [Fact p.Prime]

private theorem p_ne : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem normalize_pair {x y : ℚ_[p]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (n : ℤ) (u v : ℤ_[p]), x = (p : ℚ_[p])^n * (u : ℚ_[p]) ∧
      y = (p : ℚ_[p])^n * (v : ℚ_[p]) ∧
      (PadicInt.toZMod u ≠ 0 ∨ PadicInt.toZMod v ≠ 0) := by
  classical
  let n := if x = 0 then y.valuation else if y = 0 then x.valuation else
    min x.valuation y.valuation
  have make (z : ℚ_[p]) (hz : z ≠ 0 → n ≤ z.valuation) :
      ‖(p : ℚ_[p])^(-n)*z‖ ≤ 1 := by
    by_cases he : z = 0
    · simp [he]
    · rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (zpow_ne_zero _ p_ne) he,
        Padic.valuation_zpow, Padic.valuation_p, mul_one]
      have := hz he
      omega
  let u : ℤ_[p] := ⟨_, make x (by intro hx; by_cases hy : y = 0 <;> simp [n,hx,hy])⟩
  let v : ℤ_[p] := ⟨_, make y (by intro hy; by_cases hx : x = 0 <;> simp [n,hx,hy])⟩
  have scale (z : ℚ_[p]) : (p : ℚ_[p])^n * ((p : ℚ_[p])^(-n)*z) = z := by
    rw [← mul_assoc, ← zpow_add₀ p_ne, add_neg_cancel, zpow_zero, one_mul]
  refine ⟨n,u,v, (scale x).symm, (scale y).symm,?_⟩
  have test (z : ℚ_[p]) (hz : z ≠ 0) (he : z.valuation = n) :
      ‖(p : ℚ_[p])^(-n)*z‖ = 1 := by
    rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hz, he,
      neg_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), add_neg_cancel, zpow_zero]
  have hx : x ≠ 0 → x.valuation = n → PadicInt.toZMod u ≠ 0 := by
    intro hx he
    rw [Ne,toZMod_eq_zero,PadicInt.norm_def]
    exact not_lt.mpr (test x hx he).ge
  have hy : y ≠ 0 → y.valuation = n → PadicInt.toZMod v ≠ 0 := by
    intro hy he
    rw [Ne,toZMod_eq_zero,PadicInt.norm_def]
    exact not_lt.mpr (test y hy he).ge
  by_cases ex : x = 0
  · exact Or.inr (hy (h.resolve_left (not_not.mpr ex)) (by simp [n,ex]))
  by_cases ey : y = 0
  · exact Or.inl (hx ex (by simp [n,ex,ey]))
  rcases le_total x.valuation y.valuation with le | le
  · exact Or.inl (hx ex (by simp [n,ex,ey,min_eq_left le]))
  · exact Or.inr (hy ey (by simp [n,ex,ey,min_eq_right le]))

/-- An anisotropic binary integral quadratic form takes only even nonzero valuations. -/
theorem anisotropic_even (e f : ℤ_[p])
    (h : ∀ x y : ZMod p, x ≠ 0 ∨ y ≠ 0 →
      x^2 + PadicInt.toZMod e*x*y + PadicInt.toZMod f*y^2 ≠ 0)
    (x y : ℚ_[p]) (hc : x^2 + (e : ℚ_[p])*x*y + (f : ℚ_[p])*y^2 ≠ 0) :
    Even (x^2 + (e : ℚ_[p])*x*y + (f : ℚ_[p])*y^2).valuation := by
  have hn : x ≠ 0 ∨ y ≠ 0 := by by_contra! he; exact hc (by simp [he.1,he.2])
  obtain ⟨n,u,v,rfl,rfl,huv⟩ := normalize_pair hn
  let t : ℤ_[p] := u^2 + e*u*v + f*v^2
  have ht : PadicInt.toZMod t ≠ 0 := by
    simpa [t] using h _ _ huv
  have eq : ((p : ℚ_[p])^n*(u : ℚ_[p]))^2 +
      (e : ℚ_[p])*((p : ℚ_[p])^n*(u : ℚ_[p]))*((p : ℚ_[p])^n*(v : ℚ_[p])) +
      (f : ℚ_[p])*((p : ℚ_[p])^n*(v : ℚ_[p]))^2 = (p : ℚ_[p])^(n+n)*(t : ℚ_[p]) := by
    rw [zpow_add₀ p_ne]
    simp [t]
    ring
  rw [eq]
  exact ⟨n, (Digit.valuation ⟨ht,t,rfl,rfl⟩)⟩

theorem unramified_obstruction {d : ℤ_[p]} {c : ℚ_[p]} (hd : ¬IsSquare (PadicInt.toZMod d))
    (hc : c ≠ 0) (hv : ¬ Even c.valuation) : ¬ QNorm (d : ℚ_[p]) c := by
  rintro ⟨x,y,he⟩
  apply hv
  have test (u v : ZMod p) (huv : u ≠ 0 ∨ v ≠ 0) :
      u^2 - PadicInt.toZMod d*v^2 ≠ 0 := by
    intro h0
    by_cases hv : v = 0
    · exact (huv.resolve_right (not_not.mpr hv)) (by simpa [hv] using h0)
    · apply hd
      refine ⟨u/v,?_⟩
      symm
      rw [← sq, div_pow, div_eq_iff (pow_ne_zero _ hv)]
      exact sub_eq_zero.mp h0
  have he' : x^2 + ((0 : ℤ_[p]) : ℚ_[p])*x*y + ((-d : ℤ_[p]) : ℚ_[p])*y^2 = c := by
    simpa [sub_eq_add_neg] using he.symm
  have hv' := anisotropic_even (0 : ℤ_[p]) (-d)
    (by simpa [sub_eq_add_neg] using test) x y (he'.symm ▸ hc)
  rwa [he'] at hv'

private theorem unit_digit_unique {x : ℚ_[p]} {r s : ZMod p}
    (h : Digit x 0 r) (h' : Digit x 0 s) : r = s := by
  obtain ⟨_,u,hu,he⟩ := h
  obtain ⟨_,v,hv,hf⟩ := h'
  have eq : (u : ℚ_[p]) = (v : ℚ_[p]) := by simpa using he.symm.trans hf
  rw [← hu, ← hv, PadicInt.coe_inj.mp eq]

/-- The valuation-zero norms for an odd-valuation radicand have square residue. -/
theorem ramified_obstruction (d : ℤ_[p]) (hd : PadicInt.toZMod d ≠ 0)
    {c : ℚ_[p]} {r : ZMod p} (hc : Digit c 0 r) (hr : ¬IsSquare r) :
    ¬QNorm ((p : ℚ_[p]) * (d : ℚ_[p])) c := by
  rintro ⟨x,y,he⟩
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh
    exact hc.ne_zero (by simpa [hh.1,hh.2] using he)
  obtain ⟨n,u,v,rfl,rfl,huv⟩ := normalize_pair hn
  by_cases hu : PadicInt.toZMod u = 0
  · have hdiv : (p : ℤ_[p]) ∣ u :=
      (PadicInt.norm_lt_one_iff_dvd u).mp ((toZMod_eq_zero u).mp hu)
    obtain ⟨w,hw⟩ := hdiv
    let t := (p : ℤ_[p])*w^2 - d*v^2
    have ht : PadicInt.toZMod t ≠ 0 := by
      simpa [t,hd] using huv.resolve_left (not_not.mpr hu)
    have eq : c = (p : ℚ_[p])^(n+n+1)*(t : ℚ_[p]) := by
      rw [he,zpow_add₀ p_ne,zpow_add₀ p_ne,zpow_one,hw]
      simp [t]
      ring
    have hc' : Digit c (n+n+1) (PadicInt.toZMod t) := ⟨ht,t,rfl,eq⟩
    have := hc.valuation.symm.trans hc'.valuation
    omega
  · let t := u^2 - (p : ℤ_[p])*d*v^2
    have ht : PadicInt.toZMod t = PadicInt.toZMod u ^ 2 := by simp [t]
    have eq : c = (p : ℚ_[p])^(n+n)*(t : ℚ_[p]) := by
      rw [he,zpow_add₀ p_ne]
      simp [t]
      ring
    have hc' : Digit c (n+n) (PadicInt.toZMod u ^ 2) := ⟨pow_ne_zero _ hu,t,ht,eq⟩
    have hn' := hc.valuation.symm.trans hc'.valuation
    have hn0 : n = 0 := by omega
    simp [hn0] at hc'
    exact hr ⟨_, (unit_digit_unique hc hc').trans (pow_two _)⟩

/-- Multiplication by the norm of the quadratic generator switches the
odd-valuation scalar test to the unit test. -/
theorem norm_mul_neg {K : Type*} [Field K] {d c : K} (h : QNorm d c) :
    QNorm d (-d*c) := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨d*y,x,?_⟩
  ring

theorem square_unit {c : ℚ_[p]} {n : ℤ} {r : ZMod p}
    (h : Digit c (n+n) r) (hr : IsSquare r) (hp : p ≠ 2) : IsSquare c := by
  obtain ⟨hn,u,hu,rfl⟩ := h
  obtain ⟨a,ha⟩ := hr
  have ha' : a ≠ 0 := by intro he; simp_all
  let a0 : ℤ_[p] := a.val
  have hr0 : PadicInt.toZMod a0 = a := by simp [a0]
  let F := X^2 - C u
  have hf : ‖aeval a0 F‖ < 1 := by
    rw [← toZMod_eq_zero]
    simp [F, hr0, hu, ha, pow_two]
  have hd : ‖aeval a0 F.derivative‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    apply unit_of_residue
    have ht : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hh => hp ((Nat.dvd_prime_two_le Nat.prime_two (Fact.out : p.Prime).two_le).1 hh)
    simpa [F, derivative_pow, derivative_mul, hr0, map_ofNat] using mul_ne_zero ht ha'
  obtain ⟨v,hv,_,_⟩ := hensels_lemma (F:=F) (a:=a0) (by rwa [hd,one_pow])
  have he : v^2 = u := by simpa [F,sub_eq_zero] using hv
  refine ⟨(p : ℚ_[p])^n * (v : ℚ_[p]),?_⟩
  rw [← sq, mul_pow, ← PadicInt.coe_pow, he, pow_two, ← zpow_add₀ p_ne]

theorem norm_of_square {K : Type*} [Field K] {c : K} (d : K) (h : IsSquare c) : QNorm d c := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,0,by simpa [pow_two] using hx⟩

/-- Any unit is a quadratic norm for an odd-prime unit radicand.
This uses finite-field norm surjectivity and an explicit Hensel lift. -/
theorem norm_even_digit {d : ℤ_[p]} {c : ℚ_[p]} {n : ℤ} {r : ZMod p}
    (hd : PadicInt.toZMod d ≠ 0) (hc : Digit c (n+n) r) (hp : p ≠ 2) :
    QNorm (d : ℚ_[p]) c := by
  by_cases hs : IsSquare (PadicInt.toZMod d)
  · exact norm_split (PadicInt.coe_ne_zero.mpr (unit_of_residue hd).ne_zero)
      (square_unit (n:=0) (residue_digit d rfl hd) hs hp)
  let δ := PadicInt.toZMod d
  let A := QuadraticAlgebra (ZMod p) δ 0
  let : Fact (∀ x : ZMod p, x^2 ≠ δ + 0*x) := ⟨fun a ha =>
    hs ⟨a, by simpa [δ,pow_two] using ha.symm⟩⟩
  let : Finite A := Finite.of_injective (fun z => (z.re,z.im))
    (fun _ _ e => QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨z,hz⟩ := FiniteField.norm_surjective (K:=ZMod p) (K':=A) r
  have hz' : z.re^2 - δ*z.im^2 = r := by
    rw [Algebra.norm_apply] at hz
    change (DistribSMul.toLinearMap (ZMod p) A z).det = r at hz
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm] at hz
    simpa [QuadraticAlgebra.norm_def, δ, pow_two, mul_assoc] using hz
  obtain ⟨hr,u,hu,rfl⟩ := hc
  suffices h : QNorm (d : ℚ_[p]) (u : ℚ_[p]) by
    obtain ⟨x,y,hxy⟩ := h
    refine ⟨(p : ℚ_[p])^n*x,(p : ℚ_[p])^n*y,?_⟩
    rw [hxy,zpow_add₀ p_ne]
    ring
  by_cases hx : z.re = 0
  · have he : δ ≠ 0 := hd
    have quot : r / (-δ) = z.im^2 := by
      rw [div_eq_iff (neg_ne_zero.mpr he)]
      simpa [hx,mul_comm] using hz'.symm
    have hneg : PadicInt.toZMod (-d) = -δ := by simp [δ]
    have hnon : PadicInt.toZMod (-d) ≠ 0 := hneg ▸ neg_ne_zero.mpr he
    have dig := (residue_digit _ hu hr).div (residue_digit _ hneg (neg_ne_zero.mpr he))
    have hsq := square_unit (n:=0) (by simpa using dig) ⟨z.im, quot.trans (pow_two _)⟩ hp
    obtain ⟨v,hv⟩ := hsq
    have hdn : ((-d : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (unit_of_residue hnon).ne_zero
    have hv' := (div_eq_iff hdn).1 hv
    exact ⟨0,v,by simpa [pow_two, mul_left_comm, mul_comm] using hv'⟩
  · let y : ℤ_[p] := z.im.val
    have hy : PadicInt.toZMod y = z.im := by simp [y]
    let t : ℤ_[p] := u+d*y^2
    have ht : PadicInt.toZMod t = z.re^2 := by
      simp [t,hu,hy,← hz',δ]
    obtain ⟨x,hx'⟩ := square_unit (n:=0)
      (residue_digit t ht (pow_ne_zero _ hx)) ⟨z.re,pow_two _⟩ hp
    refine ⟨x,y,?_⟩
    have he : (u : ℚ_[p]) + (d : ℚ_[p])*(y : ℚ_[p])^2 = x^2 := by
      simpa [t,pow_two] using hx'
    linear_combination he

#print axioms unramified_obstruction
#print axioms ramified_obstruction
#print axioms square_unit
#print axioms norm_even_digit
end
end Seven.Tower.Pairing
