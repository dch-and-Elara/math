import Tower.NormMaps
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Seven.Tower.Norm
noncomputable section

def Signs (p : ℕ) : Prop :=
  Odd p ∧ 33 < p ∧ (3 : ZMod p)^((p-1)/2) = -1 ∧ (33 : ZMod p)^((p-1)/2) = -1

theorem seed_signs : Signs 797 ∧ Signs 1181 := by
  exact ⟨⟨⟨398,rfl⟩,by decide,by decide +kernel,by decide +kernel⟩,
    ⟨⟨590,rfl⟩,by decide,by decide +kernel,by decide +kernel⟩⟩

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]

theorem flip (h : Signs p) {x : F} (hx : x^2 = 3 ∨ x^2 = 33) :
    frobenius F p x = -x := by
  have e : (x^2)^((p-1)/2) = -1 := by
    rcases hx with hx|hx
    · rw [hx]
      simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (ZMod.castHom (dvd_refl p) F) h.2.2.1
    · rw [hx]
      simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (ZMod.castHom (dvd_refl p) F) h.2.2.2
  rw [← pow_mul] at e
  have hp : p = 2*((p-1)/2)+1 := by obtain ⟨k,hk⟩ := h.1; omega
  change x^p = _
  conv_lhs => rw [hp,pow_succ]
  rw [e,neg_one_mul]

def model (z : F) := z^4-2*z^3-3*z^2+4*z+1

/-- For any root of the original quartic, the second Frobenius
interchanges it with its sibling. The norm of 9+4√3 is 33. -/
theorem quartic_square (h : Signs p) (z : F) (hz : model z = 0) :
    frobenius F p (frobenius F p z) = 1-z ∧ 1-z ≠ z := by
  let σ := frobenius F p
  let s := z^2-z-2
  let t := 2*z-1
  have hs : s^2 = 3 := by unfold s; unfold model at hz; linear_combination hz
  have ht : t^2 = 9+4*s := by unfold t s; ring
  have hts : σ t ^2 = 9-4*s := by
    rw [← map_pow,ht,map_add,map_mul,map_ofNat,map_ofNat,show σ s = -s from flip h (.inl hs)]
    ring
  have hw : (t * σ t)^2 = 33 := by
    rw [mul_pow,ht,hts]; linear_combination -16*hs
  have hn (n : ℕ) (hn : 0 < n) (hn' : n ≤ 33) : (n : F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt hn (hn'.trans_lt h.2.1)
  have h2 : (2:F) ≠ 0 := by simpa using hn 2 (by decide) (by decide)
  have h33 : (33:F) ≠ 0 := by simpa using hn 33 (by decide) (by decide)
  have hy : t * σ t ≠ 0 := fun e => h33 (by rw [← hw,e]; simp)
  have he : σ (σ t) = -t := by
    apply mul_left_cancel₀ (mul_ne_zero_iff.mp hy).2
    have hw' : σ (t * σ t) = -(t * σ t) := flip h (.inr hw)
    rw [← map_mul,hw',mul_neg,mul_comm]
  unfold t at he
  rw [map_sub,map_mul,map_ofNat,map_one,map_sub,map_mul,map_ofNat,map_one] at he
  constructor
  · change σ (σ z) = _
    apply mul_left_cancel₀ h2
    linear_combination he
  · intro e
    apply hy
    rw [show t = 0 by unfold t; linear_combination -e,zero_mul]

def cycle (p : ℕ) [Fact p.Prime] [CharP F p] (z : F) : Fin 4 → F :=
  ![z, frobenius F p z, 1-z, 1-frobenius F p z]

theorem quartic_cycle (h : Signs p) (z : F) (hz : model z = 0) (i : Fin 4) :
    frobenius F p (cycle p z i) = cycle p z (i+1) := by
  have he := (quartic_square h z hz).1
  fin_cases i
  · rfl
  · exact he
  · change frobenius F p (1-z) = 1-frobenius F p z
    rw [map_sub,map_one]
  · change frobenius F p (1-frobenius F p z) = z
    rw [map_sub,map_one,he,sub_sub_cancel]

/-- Frobenius is a four-cycle on the quartic roots. The fifth finite
branch point is fixed and its coefficient is determined by parity. -/
def OrbitBits (f : ℕ) := {x : Fin 4 → Bool // ∀ i, x (i + (Fin.ofNat 4 f)) = x i}

theorem orbit_count (f : ℕ) (hf : f = 1 ∨ f = 2) : Nat.card (OrbitBits f) = 2^f := by
  unfold OrbitBits
  rcases hf with rfl|rfl <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel


variable {C : Type} [AddCommGroup C]

/-- Geometric two-torsion in branch coordinates, and rational points
as Frobenius fixed points. No count of fixed points is supplied. -/
structure Reduction (C : Type) [AddCommGroup C] (p f : ℕ) [Fact p.Prime] where
  F : Type
  field : Field F
  charF : CharP F p
  z : F
  root : model z = 0
  J : Type
  group : AddCommGroup J
  φ : J →+ J
  ι : C →+ J
  inj : Function.Injective ι
  descent : ∀ x, x ∈ ι.range ↔ φ^[f] x = x
  coords : (twice J).ker ≃ (Fin 4 → Bool)
  action : ∀ x y : (twice J).ker, φ x = y →
    ∀ i j, frobenius F p (cycle p z i) = cycle p z j → coords y j = coords x i

attribute [instance] Reduction.field Reduction.group Reduction.charF

namespace Reduction
variable {f : ℕ} (R : Reduction C p f)
def onTwo (x : (twice R.J).ker) : (twice R.J).ker :=
  ⟨R.φ x, by
    have h := congrArg R.φ (AddMonoidHom.mem_ker.mp x.property)
    simpa [AddMonoidHom.mem_ker,twice] using h⟩

theorem fixed (h : Signs p) (hf : f = 1 ∨ f = 2) (x : (twice R.J).ker) :
    R.φ^[f] x.val = x.val ↔ ∀ i, R.coords x (i + Fin.ofNat 4 f) = R.coords x i := by
  let y := R.onTwo x
  let w := R.onTwo y
  have one (i) : R.coords y (i+1) = R.coords x i :=
    R.action x y rfl _ _ (quartic_cycle h _ R.root i)
  have two (i) : R.coords w (i+2) = R.coords x i := by
    rw [show i+(2:Fin 4) = i+1+1 by rw [add_assoc]; rfl]
    exact (R.action y w rfl _ _ (quartic_cycle h _ R.root (i+1))).trans (one i)
  have key (a : Fin 4) (t : (twice R.J).ker)
      (e : ∀ i, R.coords t (i+a) = R.coords x i) :
      t.val = x.val ↔ ∀ i, R.coords x (i+a) = R.coords x i := by
    constructor
    · intro ht
      rw [show t = x from Subtype.ext ht] at e
      exact e
    · intro ex
      apply congrArg Subtype.val
      apply R.coords.injective
      funext i
      simpa only [sub_add_cancel] using (e (i-a)).trans (ex (i-a)).symm
  rcases hf with rfl|rfl
  · exact key 1 y one
  · exact key 2 w two

include R in
theorem orbit_equiv (h : Signs p) (hf : f = 1 ∨ f = 2) :
    Nonempty ((twice C).ker ≃ OrbitBits f) := by
  let lift (x : (twice C).ker) : (twice R.J).ker := ⟨R.ι x, by
    have he := congrArg R.ι (AddMonoidHom.mem_ker.mp x.property)
    simpa [AddMonoidHom.mem_ker,twice] using he⟩
  let g : (twice C).ker → OrbitBits f := fun x =>
    ⟨R.coords (lift x),(R.fixed h hf _).mp ((R.descent _).mp ⟨x,rfl⟩)⟩
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
  · intro x y e
    have hl : lift x = lift y := R.coords.injective (congrArg Subtype.val e)
    exact Subtype.ext (R.inj (congrArg Subtype.val hl))
  · rintro ⟨v,hv⟩
    obtain ⟨t,rfl⟩ := R.coords.surjective v
    obtain ⟨x,hx⟩ := (R.descent _).mpr ((R.fixed h hf t).mpr hv)
    have ht : x ∈ (twice C).ker := by
      rw [AddMonoidHom.mem_ker]
      apply R.inj
      simp only [twice,nsmulAddMonoidHom_apply,map_nsmul,hx,map_zero]
      exact t.property
    exact ⟨⟨x,ht⟩,Subtype.ext (congrArg R.coords (show lift ⟨x,ht⟩ = t from Subtype.ext hx))⟩

end Reduction
end
#print axioms Reduction.orbit_equiv
#print axioms seed_signs
#print axioms quartic_cycle
end Seven.Tower.Norm
