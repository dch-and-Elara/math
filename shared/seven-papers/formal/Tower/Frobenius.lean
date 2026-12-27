import Tower.PrivateSigns
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Seven.Tower.SignAction
open Seven.Characters IntermediateField Seven.Tower.Primes.Data
noncomputable section

abbrev O := integralClosure ℤ L

/-- Only congruences on a finite subextension are needed. The prime of
the algebraic integers above the rational prime is allowed to vary. -/
def AtPrime (N : IntermediateField ℚ L) (p : ℕ) (P : Ideal O) (g : Aut) : Prop :=
  P.IsPrime ∧ (p : O) ∈ P ∧ ∀ x y : O, x.val ∈ N → y.val = g x.val →
    Ideal.Quotient.mk P y = (Ideal.Quotient.mk P x)^p

/-- Chebotarev, finite Galois version with a chosen prime above p.
The lift of the prime to the integral closure is by lying over. -/
def Chebotarev : Prop :=
  ∀ (N : IntermediateField ℚ L), FiniteDimensional ℚ N → IsGalois ℚ N →
  ∀ (g : Aut) (b : ℕ), ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ P, AtPrime N p P g

lemma AtPrime.restrict {K N : IntermediateField ℚ L} {p : ℕ} {P : Ideal O} {g σ : Aut}
    (h : AtPrime N p P g) (inc : K ≤ N) (e : ∀ x ∈ K, g x = σ x) :
    AtPrime K p P σ :=
  ⟨h.1,h.2.1,fun x y hx hy => h.2.2 x y (inc hx) (hy.trans (e _ hx).symm)⟩

lemma Chebotarev.extra (ch : Chebotarev) (K : IntermediateField ℚ L)
    [FiniteDimensional ℚ K] (s : Finset L) (g : Aut) (b : ℕ) :
    ∃ (p : ℕ) (P : Ideal O) (N : IntermediateField ℚ L),
    p.Prime ∧ b < p ∧ K ≤ N ∧ (∀ x ∈ s, x ∈ N) ∧ AtPrime N p P g := by
  let M := K ⊔ IntermediateField.adjoin ℚ (s : Set L)
  have f : FiniteDimensional ℚ M := by unfold M; infer_instance
  let N := normalClosure ℚ M L
  obtain ⟨p,hp,hb,P,h⟩ := ch N (normalClosure.is_finiteDimensional ℚ M L)
    (IsGalois.normalClosure ℚ M L) g b
  refine ⟨p,P,N,hp,hb,le_sup_left.trans M.le_normalClosure,fun x hx => ?_,h⟩
  exact M.le_normalClosure ((le_sup_right : IntermediateField.adjoin ℚ (s : Set L) ≤ M)
    (IntermediateField.subset_adjoin ℚ (s : Set L) hx))

def act (g : Aut) (x : O) : O :=
  ⟨g x.val,IsIntegral.map (g.restrictScalars ℤ) x.property⟩

lemma act_neg (g : Aut) (x : O) : act g (-x) = -act g x := Subtype.ext (map_neg _ _)

lemma AtPrime.two {N : IntermediateField ℚ L} {p : ℕ} {P : Ideal O} {g : Aut}
    (h : AtPrime N p P g) {x : O} (hx : x.val ∈ N) (hx' : g x.val ∈ N) :
    Ideal.Quotient.mk P (act g (act g x)) = (Ideal.Quotient.mk P x)^(p*p) := by
  rw [h.2.2 (act g x) _ hx' rfl, h.2.2 x _ hx rfl, pow_mul]

def fixedSign (g : Aut) (x : L) : Bool := by
  classical
  exact decide (g (g x) ≠ x)

def bit (b : Bool) : Bit := if b then 1 else 0

theorem changeSign (g σ : Aut) (x : L) (u : Bool) (nx : x ≠ 0)
    (s : σ (σ (x^2)) = x^2) (h : g (g x) = (sign (bit u) : L) * σ (σ x)) :
    fixedSign g x = (fixedSign σ x ^^ u) := by
  rw [map_pow,map_pow] at s
  have e : -x ≠ x := by
    intro h'
    apply nx
    linear_combination -h'/2
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ s with hs|hs <;> cases u <;>
    simp [fixedSign,h,hs,e,bit,sign]

/-- Quadratic Euler test in a degree-two residue field. -/
def euler (p : ℕ) (P : Ideal O) (a : O) : Bool := by
  classical
  exact decide ((Ideal.Quotient.mk P a)^((p*p-1)/2) ≠ 1)

theorem euler_eq {N : IntermediateField ℚ L} {p : ℕ} {P : Ideal O} {g : Aut}
    (h : AtPrime N p P g) {x : O} (hx : x.val ∈ N) (hx' : g x.val ∈ N)
    (sq : g (g (x.val^2)) = x.val^2) (odd : Odd p)
    (unit : (2:O) * x^2 ∉ P) :
    euler p P (x^2) = fixedSign g x.val := by
  classical
  have : P.IsPrime := h.1
  let ρ := Ideal.Quotient.mk P
  have nz : ρ ((2:O)*x^2) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp unit
  rw [map_mul,map_ofNat,map_pow] at nz
  have hn : ρ x ≠ 0 := fun e => nz (by simp [e])
  have h2 : (2 : O ⧸ P) ≠ 0 := fun e => nz (by rw [e,zero_mul])
  have e : -(ρ x) ≠ ρ x := by
    intro he
    apply mul_ne_zero h2 hn
    rw [two_mul]
    exact (neg_eq_iff_add_eq_zero.mp he)
  have k : 2*((p*p-1)/2)+1 = p*p := by
    obtain ⟨d,hd⟩ := odd.mul odd
    omega
  have t : ρ (act g (act g x)) = (ρ (x^2))^((p*p-1)/2) * ρ x := by
    rw [map_pow,← pow_mul,← pow_succ,k]
    exact h.two hx hx'
  unfold euler fixedSign
  apply decide_eq_decide.mpr
  apply not_congr
  change ρ (x ^ 2) ^ _ = 1 ↔ _
  rw [← mul_left_inj' hn,one_mul,← t]
  rw [map_pow,map_pow] at sq
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with h1|h1
  · rw [show act g (act g x) = x from Subtype.ext h1,h1]
    simp
  · rw [show act g (act g x) = -x from Subtype.ext h1,map_neg]
    refine ⟨fun f => (e f).elim,fun f => ?_⟩
    exact (e (by rw [← map_neg,show -x = x from Subtype.ext (h1.symm.trans f)])).elim

#print axioms euler_eq
end
end Seven.Tower.SignAction
