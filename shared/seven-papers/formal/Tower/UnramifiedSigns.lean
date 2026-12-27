import Tower.Conjugate
import Mathlib.Algebra.QuadraticAlgebra.Integral

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data Seven.Descent.FirstPair
noncomputable section
local notation "d" => Seven.Descent.FirstPair.radical
variable {N : IntermediateField ℚ L} [Normal ℚ N]

lemma closed (g : Aut) {x : L} (h : x ∈ N) : g x ∈ N := by
  have e := AlgEquiv.restrictNormal_apply N g ⟨x,h⟩
  exact e ▸ (g.restrictNormal N ⟨x,h⟩).property

def Place.pull (v : Place N) (g : Aut) : Place N where
  ord x := v.ord (g x)
  one := by rw [map_one,v.one]
  mul := by
    intro x y hx hy nx ny
    rw [map_mul,v.mul (closed g hx) (closed g hy)
      ((map_ne_zero_iff _ g.injective).mpr nx) ((map_ne_zero_iff _ g.injective).mpr ny)]

structure Above (N : IntermediateField ℚ L) (p : ℕ) extends Place N where
  positive : ∀ x ∈ N, IsIntegral ℤ x → x ≠ 0 → 0 ≤ ord x
  unramified : ord p = 1
  unit : ∀ q : ℕ, q.Prime → q ≠ p → ord q = 0

variable (ι : K →ₐ[ℚ] L) (inside : ∀ x, ι x ∈ N)
  (σ : Aut) (flip : σ (ι d) = -ι d)

lemma inject_integral {x : K} (h : IsIntegral ℤ x) : IsIntegral ℤ (ι x) :=
  IsIntegral.map (ι.restrictScalars ℤ) h

include inside flip in
lemma weights {p q : ℕ} (v : Above N p) (a : K) (ha : IsIntegral ℤ a) (hq : q.Prime)
    (nm : Algebra.norm ℚ a = (q:ℚ)^2) :
    v.ord (ι a) + v.ord (ι (star a)) + (v.ord (σ (ι a)) + v.ord (σ (ι (star a)))) =
      v.ord (q:L) + v.ord (q:L) ∧
    0 ≤ v.ord (ι a) ∧ 0 ≤ v.ord (ι (star a)) ∧
    0 ≤ v.ord (σ (ι a)) ∧ 0 ≤ v.ord (σ (ι (star a))) := by
  have h := four_norm ι σ flip a q nm
  have nq : (q:L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have nn : ι a * ι (star a) * (σ (ι a) * σ (ι (star a))) ≠ 0 := by rw [h]; exact pow_ne_zero _ nq
  obtain ⟨nab,ncd⟩ := mul_ne_zero_iff.mp nn
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp nab
  obtain ⟨nc,nd⟩ := mul_ne_zero_iff.mp ncd
  have ia := inject_integral ι ha
  have ib := inject_integral ι (show IsIntegral ℤ (star a) from
    QuadraticAlgebra.isIntegral_star_iff.mpr ha)
  have hc := closed σ (inside a)
  have hd := closed σ (inside (star a))
  refine ⟨?_,v.positive _ (inside a) ia na,v.positive _ (inside _) ib nb,
    v.positive _ hc (IsIntegral.map (σ.restrictScalars ℤ) ia) nc,
    v.positive _ hd (IsIntegral.map (σ.restrictScalars ℤ) ib) nd⟩
  have e := congrArg v.ord h
  rw [v.mul (N.mul_mem (inside _) (inside _)) (N.mul_mem hc hd) nab ncd,
      v.mul (inside _) (inside _) na nb,v.mul hc hd nc nd,pow_two,
      v.mul (N.natCast_mem _) (N.natCast_mem _) nq nq] at e
  exact e

include inside flip in
theorem private_support {I : Type} (q : I → ℕ) (pr : ∀ i, (q i).Prime)
    (inj : Function.Injective q) (a : I → K) (integ : ∀ i, IsIntegral ℤ (a i))
    (nm : ∀ i, Algebra.norm ℚ (a i) = (q i:ℚ)^2)
    (mark : ∀ i, ∃ v : Above N (q i), v.ord (ι (a i)) = 1) :
    Separating N (fun i => ι (a i) * σ (ι (a i))) := by
  have ne (i : I) : ι (a i) ≠ 0 := by
    intro h
    have e := four_norm ι σ flip (a i) (q i) (nm i)
    rw [h,zero_mul,zero_mul] at e
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (pr i).ne_zero : (q i:L) ≠ 0) e.symm
  obtain ⟨τ,ht,hm⟩ := transposition ι σ flip
  have exchange := swap ι σ τ ht hm flip
  apply twin_places (fun i => inside (a i)) ne σ (fun i => closed σ (inside _))
  intro i
  obtain ⟨v,hi⟩ := mark i
  have w (j : I) := weights ι inside σ flip v (a j) (integ j) (pr j) (nm j)
  refine ⟨v.toPlace,v.toPlace.pull τ,fun j => (congrArg v.ord (ht _)).symm,hi,?_,?_⟩
  · change v.ord _ = 0 ∨ v.ord (τ _) = 0
    rw [exchange]
    have h := w i
    rw [v.unramified] at h
    omega
  · intro j hj
    change v.ord _ = 0 ∧ v.ord _ = 0 ∧ v.ord (τ _) = 0
    rw [exchange]
    have h := w j
    rw [v.unit _ (pr j) (fun e => hj (inj e))] at h
    omega

#print axioms private_support
end
end Seven.Tower.SignAction
