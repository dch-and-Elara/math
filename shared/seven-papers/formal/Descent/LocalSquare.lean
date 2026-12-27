import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped Pointwise
open Polynomial

namespace Seven.Descent

set_option linter.style.haveILetI false

section Complete

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

theorem basis_mem_span_smul (b : Module.Basis ι R M) (r : R) (x : M) :
    x ∈ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R M) ↔ ∀ i, r ∣ b.repr x i := by
  classical
  haveI := Fintype.ofFinite ι
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, _, rfl⟩ i
    exact ⟨b.repr y i, by simp [smul_eq_mul]⟩
  · intro h
    choose y hy using h
    refine ⟨b.equivFun.symm y, Submodule.mem_top, ?_⟩
    apply b.equivFun.injective
    funext i
    change (b.equivFun (r • b.equivFun.symm y)) i = b.repr x i
    rw [map_smul, b.equivFun.apply_symm_apply, Pi.smul_apply, smul_eq_mul, ← hy]

theorem complete_of_basis (b : Module.Basis ι R M) (r : R)
    [IsAdicComplete (Ideal.span {r} : Ideal R) R] :
    IsAdicComplete (Ideal.span {r} : Ideal R) M := by
  classical
  haveI := Fintype.ofFinite ι
  have hmem (n : ℕ) (x : M) :
      x ∈ (Ideal.span {r} : Ideal R) ^ n • (⊤ : Submodule R M) ↔
        ∀ i, r ^ n ∣ b.repr x i := by
    rw [Ideal.span_singleton_pow, basis_mem_span_smul b]
  rw [isAdicComplete_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨fun x hx => ?_⟩
    apply b.equivFun.injective
    funext i
    change b.repr x i = b.repr 0 i
    rw [map_zero, zero_apply]
    apply IsHausdorff.haus' (I := (Ideal.span {r} : Ideal R))
    intro n
    have hn := (hmem n (x - 0)).mp (SModEq.sub_mem.mp (hx n)) i
    rw [SModEq.sub_mem, sub_zero, ← Ideal.one_eq_top, smul_eq_mul, mul_one,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa using hn
  · refine ⟨fun f hf => ?_⟩
    have hf' (i : ι) : ∀ {k n}, k ≤ n →
        b.repr (f k) i ≡ b.repr (f n) i
          [SMOD ((Ideal.span {r} : Ideal R) ^ k • (⊤ : Submodule R R))] := by
      intro k n hkn
      have hn := (hmem k (f k - f n)).mp (SModEq.sub_mem.mp (hf hkn)) i
      rw [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa only [map_sub, sub_apply] using hn
    choose l hl using fun i =>
      IsPrecomplete.prec' (I := (Ideal.span {r} : Ideal R)) (fun n => b.repr (f n) i) (hf' i)
    refine ⟨b.equivFun.symm l, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    intro i
    have hn := hl i n
    rw [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn
    have hi : b.repr (b.equivFun.symm l) i = l i := congrFun (b.equivFun.apply_symm_apply l) i
    simpa only [map_sub, sub_apply, hi] using hn

end Complete

section Lifting

variable {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]

/-- Perturb a square by its derivative squared times an element of the henselian ideal. -/
theorem square_of_scaled_error {u y c : R} (hc : c ∈ I) (h : u = y ^ 2 + (2*y)^2*c) :
    IsSquare u := by
  let F : R[X] := X ^ 2 + X - C c
  have h0 : F.eval 0 ∈ I := by simpa [F] using I.neg_mem hc
  have h1 : IsUnit (Ideal.Quotient.mk I (F.derivative.eval 0)) := by simp [F]
  obtain ⟨z, hz, _⟩ := HenselianRing.exists_isRoot h0 h1
  have hz' : z^2+z-c = 0 := by simpa [F, IsRoot] using hz
  refine ⟨y + 2*y*z, ?_⟩
  rw [h]
  linear_combination -(2*y)^2 * hz'

/-- For a unit derivative, an error in the henselian ideal suffices. -/
theorem square_of_unit_derivative {u y : R} (hy : IsUnit (2*y)) (h : u-y^2 ∈ I) :
    IsSquare u := by
  obtain ⟨s, hs⟩ := hy.pow 2
  apply square_of_scaled_error (I := I) (y := y) (c := (↑s⁻¹ : R) * (u-y^2))
  · exact I.mul_mem_left _ h
  · rw [← hs, ← mul_assoc, Units.mul_inv, one_mul]
    ring

theorem square_of_dyadic_error {u y c : R} (hy : IsUnit y) (hc : (2 : R) ∈ I)
    (h : u - y^2 = 8*c) : IsSquare u := by
  obtain ⟨s, hs⟩ := hy.pow 2
  apply square_of_scaled_error (I := I) (y := y) (c := 2 * (↑s⁻¹ : R) * c)
  · exact I.mul_mem_right _ (I.mul_mem_right _ hc)
  · rw [show (2*y)^2 = 4*↑s by rw [hs]; ring]
    calc
      u = y^2 + 8*c := by rw [← h]; ring
      _ = _ := by
        have hu : (↑s : R) * ↑s⁻¹ = 1 := Units.mul_inv s
        calc
          y^2 + 8*c = y^2 + 8 * ((↑s : R) * ↑s⁻¹) * c := by rw [hu, mul_one]
          _ = _ := by ring

end Lifting

namespace Padic

variable (p : ℕ) [Fact p.Prime]

abbrev Quad (a b : ℤ) := QuadraticAlgebra ℤ_[p] (a : ℤ_[p]) (b : ℤ_[p])

theorem quad_complete (a b : ℤ) :
    IsAdicComplete (Ideal.span {(p : Quad p a b)}) (Quad p a b) := by
  haveI : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have hs : (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] (Quad p a b)) =
      Ideal.span {(p : Quad p a b)} := by simp [Ideal.map_span]
  rw [← hs, IsAdicComplete.map_algebraMap_iff]
  exact complete_of_basis (QuadraticAlgebra.basis _ _) _

theorem scalar_henselian : HenselianRing ℤ_[p] (Ideal.span {(p : ℤ_[p])}) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

theorem quad_henselian (a b : ℤ) :
    HenselianRing (Quad p a b) (Ideal.span {(p : Quad p a b)}) := by
  letI := quad_complete p a b
  infer_instance

theorem int_isUnit (x : ℤ) (h : ¬(p : ℤ) ∣ x) : IsUnit (x : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt fun hlt =>
    h (PadicInt.norm_intCast_lt_one_iff.mp hlt))

theorem two_not_dvd (hp : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have h' : p ∣ 2 := by exact_mod_cast h
  have hp' := (Nat.dvd_prime Nat.prime_two).mp h'
  exact hp (hp'.resolve_left (Fact.out : Nat.Prime p).ne_one)

theorem scalar_odd (u y : ℤ) (hp : p ≠ 2) (hy : ¬(p : ℤ) ∣ y)
    (h : (p : ℤ) ∣ u-y^2) : IsSquare (u : ℤ_[p]) := by
  letI := scalar_henselian p
  apply square_of_unit_derivative (I := Ideal.span {(p : ℤ_[p])}) ((int_isUnit p 2 (two_not_dvd p hp)).mul (int_isUnit p y hy))
  rw [Ideal.mem_span_singleton]
  have hh := (PadicInt.pow_p_dvd_int_iff (p := p) 1 (u-y^2)).mpr (by simpa using h)
  simpa using hh

theorem scalar_two (u y : ℤ) (hy : ¬(2 : ℤ) ∣ y)
    (h : (8 : ℤ) ∣ u-y^2) : IsSquare (u : ℤ_[2]) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI := scalar_henselian 2
  obtain ⟨k, hk⟩ := h
  have h' : (u : ℤ_[2]) - (y : ℤ_[2])^2 = 8 * (k : ℤ_[2]) := by exact_mod_cast hk
  exact square_of_dyadic_error (I := Ideal.span {(2 : ℤ_[2])}) (int_isUnit 2 y hy)
    (Ideal.subset_span (Set.mem_singleton 2)) h'

noncomputable abbrev qmk (a b x y : ℤ) : Quad p a b := ⟨x,y⟩

theorem quad_isUnit (a b r s : ℤ) (h : ¬(p : ℤ) ∣ r*r+b*r*s-a*s*s) :
    IsUnit (qmk p a b r s) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  have he : (qmk p a b r s).norm = ((r*r+b*r*s-a*s*s : ℤ) : ℤ_[p]) := by
    simp [QuadraticAlgebra.norm]
  rw [he]
  exact int_isUnit p _ h

theorem quad_error (a b u v r s k x y : ℤ)
    (hx : u - (r*r+a*s*s) = k*x)
    (hy : v - (r*s+s*r+b*s*s) = k*y) :
    qmk p a b u v - qmk p a b r s ^ 2 = (k : Quad p a b) * qmk p a b x y := by
  apply QuadraticAlgebra.ext
  · simpa [pow_two] using (show (u : ℤ_[p]) - ((r : ℤ_[p])*(r : ℤ_[p]) +
        (a : ℤ_[p])*(s : ℤ_[p])*(s : ℤ_[p])) = (k : ℤ_[p])*(x : ℤ_[p]) by exact_mod_cast hx)
  · simpa [pow_two] using (show (v : ℤ_[p]) - ((r : ℤ_[p])*(s : ℤ_[p]) +
        (s : ℤ_[p])*(r : ℤ_[p])+(b : ℤ_[p])*(s : ℤ_[p])*(s : ℤ_[p])) =
          (k : ℤ_[p])*(y : ℤ_[p]) by exact_mod_cast hy)

theorem quad_odd (a b u v r s : ℤ) (hp : p ≠ 2)
    (hu : ¬(p : ℤ) ∣ r*r+b*r*s-a*s*s)
    (hr : (p : ℤ) ∣ u-(r*r+a*s*s))
    (hi : (p : ℤ) ∣ v-(r*s+s*r+b*s*s)) :
    IsSquare (qmk p a b u v) := by
  letI := quad_henselian p a b
  have h2 : IsUnit (2 : Quad p a b) := by
    exact (int_isUnit p 2 (two_not_dvd p hp)).map (algebraMap ℤ_[p] (Quad p a b))
  apply square_of_unit_derivative (I := Ideal.span {(p : Quad p a b)})
    (h2.mul (quad_isUnit p a b r s hu))
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hi
  rw [Ideal.mem_span_singleton]
  exact ⟨qmk p a b x y, quad_error p a b u v r s p x y hx hy⟩

theorem quad_two (a b u v r s : ℤ)
    (hu : ¬(2 : ℤ) ∣ r*r+b*r*s-a*s*s)
    (hr : (8 : ℤ) ∣ u-(r*r+a*s*s))
    (hi : (8 : ℤ) ∣ v-(r*s+s*r+b*s*s)) :
    IsSquare (qmk 2 a b u v) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI := quad_henselian 2 a b
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hi
  have h' := quad_error 2 a b u v r s 8 x y hx hy
  exact square_of_dyadic_error (I := Ideal.span {(2 : Quad 2 a b)})
    (quad_isUnit 2 a b r s hu) (Ideal.subset_span (Set.mem_singleton 2)) (by simpa using h')

end Padic
end Seven.Descent



