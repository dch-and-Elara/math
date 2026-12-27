import Tower.NormPlacesReduction
import Mathlib.FieldTheory.Finite.GaloisField

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian Seven.Descent Seven.Descent.Global Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField

theorem packet_exact {D : Data} {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (inPacket : p ∈ packetSupport D s) : ¬ p^2 ∣ integralPacket D s := by
  classical
  obtain ⟨i,hi,side⟩ := packet_mem.mp inPacket
  have no : ¬ p ∣ integralPacket D (s.erase i) := by
    intro h
    obtain ⟨j,hj,hp'⟩ := packet_mem.mp ((packet_dvd hp).mp h)
    have neq := (mem_erase.mp hj).1
    unfold Data.P Data.Q at side hp'
    rcases side with h1 | h1 <;> rcases hp' with h2 | h2 <;>
      have h := D.increasing.injective (h1.symm.trans h2) <;> omega
  have div : p ∣ D.P i * D.Q i := by
    rcases side with rfl | rfl
    · exact (pair_exact i).1.1
    · exact (pair_exact i).2.1
  obtain ⟨q,hq⟩ := div
  have hn : ¬ p ∣ q := by
    intro h
    have e : p^2 ∣ D.P i * D.Q i := by rw [hq,pow_two]; exact Nat.mul_dvd_mul_left p h
    rcases side with rfl | rfl
    · exact (pair_exact i).1.2 e
    · exact (pair_exact i).2.2 e
  rw [← insert_erase hi,integralPacket,prod_insert (notMem_erase _ _),hq, mul_assoc,pow_two,
    Nat.mul_dvd_mul_iff_left hp.pos]
  exact not_or.mpr ⟨hn,no⟩ ∘ hp.dvd_mul.mp

theorem range_card_two {A C : Type} [AddCommGroup A] [AddCommGroup C] (k : A →+ C)
    (ker : k.ker = (twice A).range) (ix : (twice A).range.index = 2) : Nat.card k.range = 2 := by
  rw [← AddSubgroup.index_ker,ker,ix]

theorem line_two {C : Type} [AddCommGroup C] (U : AddSubgroup C) (c : C)
    (hc : c ≠ 0) (mem : c ∈ U) (card : Nat.card U = 2) :
    ∀ x, x ∈ U ↔ x = 0 ∨ x = c := by
  let _ : Finite U := Nat.finite_of_card_ne_zero (card.trans_ne (by decide))
  let f : Bool → U := fun b => if b then ⟨c,mem⟩ else 0
  have inj : Function.Injective f := by
    intro a b h
    have he := congrArg (fun z : U => (z : C)) h
    cases a <;> cases b
    · rfl
    · exact False.elim (hc ((show (0 : C) = c from he).symm))
    · exact False.elim (hc (show c = (0 : C) from he))
    · rfl
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [card]⟩).2
  intro x
  constructor
  · intro hx
    obtain ⟨b,hb⟩ := surj ⟨x,hx⟩
    have he := congrArg (fun z : U => (z : C)) hb
    cases b
    · exact .inl (show (0 : C) = x from he).symm
    · exact .inr (show c = x from he).symm
  · rintro (rfl|rfl)
    · exact U.zero_mem
    · exact mem

/-- The nonsplit Kummer comparison in one unramified quartic factor.
The hypotheses on the extension and irreducibility are supplied to
the external comparison below. The ordinate-zero evaluation here is
the usual branch point formula. -/
structure QuarticKummer (L : Local) (p : ℕ) (t r : ℤ) where
  E : Geometric L.q
  F : Type
  field : Field F
  char0 : CharZero F
  theta : F
  k : L.A →+ Additive (Sq F)
  l : L.B →+ Additive (Sq F)
  a : L.A → E.V
  b : L.B → E.V
  ha : ∀ x, a x + a x = E.ι (L.q.i x)
  hb : ∀ y, b y + b y = E.ι (L.q.j y)
  classes : ∀ x y, k x = l y ↔ ∃ z : E.V, z+z = 0 ∧ ∀ g,
    E.ordinary (a x) g = E.signed (b y) g + E.ordinary z g
  kerL : k.ker = (twice L.A).range
  kerR : l.ker = (twice L.B).range
  indexL : (twice L.A).range.index = 2
  indexR : (twice L.B).range.index = 2
  branchL : Additive.ofMul (cl (-(t : F)*theta)) ∈ k.range
  branchR : Additive.ofMul (cl (-((t*r : ℤ) : F)*theta)) ∈ l.range
  theta_ne : theta ≠ 0
  unitSquare : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → IsSquare (u : F)
  valuation : F → ℤ
  valuation_mul : ∀ a b, a ≠ 0 → b ≠ 0 → valuation (a*b) = valuation a + valuation b
  valuation_theta : valuation theta = 0
  valuation_int : ∀ u : ℤ, (p : ℤ) ∣ u → ¬ (p : ℤ)^2 ∣ u → valuation (u : F) = 1

attribute [instance] QuarticKummer.field QuarticKummer.char0

namespace QuarticKummer
variable {L : Local} {p : ℕ} {t r : ℤ} (K : QuarticKummer L p t r)

include K in
theorem outside [Fact p.Prime] (odd : Odd p) (ht : (p : ℤ) ∣ t)
    (ht2 : ¬ (p : ℤ)^2 ∣ t) (hr : ¬ (p : ℤ) ∣ r) : L.Outside := by
  have nt : t ≠ 0 := fun e => ht2 (e.symm ▸ dvd_zero _)
  have nr : r ≠ 0 := fun e => hr (e.symm ▸ dvd_zero _)
  have nz : -(t : K.F)*K.theta ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr nt)) K.theta_ne
  have nval : K.valuation (-(t : K.F)*K.theta) = 1 := by
    rw [← Int.cast_neg,K.valuation_mul _ _ (Int.cast_ne_zero.mpr (neg_ne_zero.mpr nt)) K.theta_ne,
      K.valuation_theta,K.valuation_int _ (Int.dvd_neg.mpr ht) (mt Int.dvd_neg.mp ht2),add_zero]
  have nonSquare : ¬ IsSquare (-(t : K.F)*K.theta) := by
    rintro ⟨z,hz⟩
    have hn : z ≠ 0 := fun e => nz (by rw [hz,e,zero_mul])
    rw [hz,K.valuation_mul _ _ hn hn] at nval
    omega
  let c : Additive (Sq K.F) := Additive.ofMul (cl (-(t : K.F)*K.theta))
  have nc : c ≠ 0 := mt (cl_eq _).mp nonSquare
  have br : c ∈ K.l.range := by
    have right := K.branchR
    rw [Int.cast_mul,show -((t : K.F)*(r : K.F))*K.theta = (r : K.F)*(-(t : K.F)*K.theta) by ring,
      cl_mul (Int.cast_ne_zero.mpr nr) nz,(cl_eq _).mpr (K.unitSquare r hr),one_mul] at right
    exact right
  have compare (x : L.A) (y : L.B) : K.k x = K.l y ↔ K.E.coincide x y :=
    (K.classes x y).trans (K.E.coincide_of_halves x y _ _ (K.ha x) (K.hb y)).symm
  refine .inr (.inr ⟨K.E,_,_,K.k,K.l,c,p,inferInstance,GaloisField p 2,inferInstance,
    algebraMap _ _,0,fun _ => 0,odd,GaloisField.card p 2 (by decide),fun _ _ => rfl,compare,?_,?_⟩)
  · exact line_two _ c nc K.branchL (range_card_two K.k K.kerL K.indexL)
  · simpa only [add_zero] using line_two _ c nc br (range_card_two K.l K.kerR K.indexR)

end QuarticKummer

structure QuarticRules (D : Data) where
  compare : ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime], p ≠ 2 → overPrime w p →
    (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1 → D.residue n p = 1 →
    Prime (p : Global.O .J) → ¬ p ∣ 2*3*11*71 →
    ∀ t r : ℤ, D.radicand n = r → t ≠ 0 → r ≠ 0 →
    (∃ g, D.stepSign n (placeRestrict D n (.inr w) g) = true) →
    QuarticKummer (finiteLocal D n t w) p t r

theorem outside_at_future {D : Data} (C : FiniteCompletions D) (Q : QuarticRules D)
    {n p : ℕ} [Fact p.Prime] {w : FinitePlace (D.K n)} (odd : p ≠ 2) (above : overPrime w p)
    (e : (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1) (f : D.residue n p = 1 ∨ D.residue n p = 2)
    (prime : Prime (p : Global.O .J)) (good : ¬ p ∣ 2*3*11*71)
    (t r : ℤ) (step : D.radicand n = r) (ht : (p : ℤ) ∣ t) (ht2 : ¬ (p : ℤ)^2 ∣ t)
    (hr : ¬ (p : ℤ) ∣ r) : (finiteLocal D n t w).Outside := by
  have hp : p.Prime := Fact.out
  rcases f with f | f
  · classical
    by_cases other : ∃ g, D.stepSign n (placeRestrict D n (.inr w) g) = true
    · exact (Q.compare n w p odd above e f prime good t r step (fun h => ht2 (h.symm ▸ dvd_zero _))
        (fun h => hr (h.symm ▸ dvd_zero _)) other).outside (hp.odd_of_ne_two odd) ht ht2 hr
    · let act : placeGal D n (.inr w) → Pic (placeClosure D n (.inr w)) →+
          Pic (placeClosure D n (.inr w)) := (actual D n t).localAct (.inr w)
      exact Coeff.split_outside act (fun g => D.stepSign n (placeRestrict D n (.inr w) g))
        (fun g => Bool.eq_false_iff.mpr fun h => other ⟨g,h⟩)
  · apply actual_split_outside D n t (.inr w)
    change IsSquare (localRat D n (.inr w) (D.radicand n))
    rw [step]
    exact C.evenUnit n w p hp odd above f r hr

end
#print axioms packet_exact
#print axioms QuarticKummer.outside
#print axioms outside_at_future
end Seven.Tower.Norm
