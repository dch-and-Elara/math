import Tower.NormCohomology
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Commute

namespace Seven.Tower.Pairing
open Seven.Tower.Norm
noncomputable section

variable {S : Sites} (C : Coeff S)

def signCochain (D : C.M) (χ : S.G → Bool) (g : S.G) : C.M :=
  if χ g then D else 0

/-- The image of the two-Kummer cocycle in the Jacobian, after subtracting
the coboundary of the chosen geometric half, has this signed-point form.
Local triviality is the Selmer condition on this representative. -/
def signCycle (D : C.M) (χ : S.G → Bool) (hc : IsLocallyConstant χ)
    (hχ : ∀ g h, χ (g*h) = (χ g ^^ χ h))
    (hD : ∀ g, C.act g D = if χ g then -D else D)
    (hl : ∀ v, ∃ E : C.L v, ∀ g,
      C.embed v (signCochain C D χ (S.res v g)) = C.localAct v g E - E) : C.cycles := by
  refine ⟨signCochain C D χ,hc.comp (fun (b : Bool) => if b then D else 0),?_,hl,1,-D,?_⟩
  · intro g h
    simp only [signCochain,hχ]
    cases hg : χ g <;> cases χ h <;> simp [hg,hD]
  · funext g
    simp only [Coeff.boundary,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_neg,Pi.smul_apply,pow_one]
    cases hg : χ g <;> simp [signCochain,hD,hg,two_nsmul,sub_eq_add_neg]

theorem signClass_two (D : C.M) (χ : S.G → Bool) (hc : IsLocallyConstant χ)
    (hχ : ∀ g h, χ (g*h) = (χ g ^^ χ h))
    (hD : ∀ g, C.act g D = if χ g then -D else D)
    (hl : ∀ v, ∃ E : C.L v, ∀ g,
      C.embed v (signCochain C D χ (S.res v g)) = C.localAct v g E - E) :
    (2:ℕ) • C.cls (signCycle C D χ hc hχ hD hl) = 0 := by
  rw [← map_nsmul]
  have hp : (2:ℕ) • signCycle C D χ hc hχ hD hl ∈ C.principal := by
    refine ⟨-D,?_⟩
    funext g
    change C.act g (-D) - -D = (2:ℕ) • signCochain C D χ g
    cases hg : χ g <;> simp [signCochain,hD,hg,two_nsmul,sub_eq_add_neg]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hp

/-- The half constructed by tangency solves the first local coboundary
equation when the graph class is anti-invariant. -/
theorem sign_local_half (D : C.M) (χ : S.G → Bool) (v : S.V) (E : C.L v)
    (hE : C.embed v D + (2:ℕ) • E = 0)
    (ha : ∀ g, C.localAct v g E = if χ (S.res v g) then -E else E) (g : S.Gv v) :
    C.embed v (signCochain C D χ (S.res v g)) = C.localAct v g E - E := by
  by_cases hg : χ (S.res v g)
  · simp [signCochain,ha,hg]
    rw [eq_neg_of_add_eq_zero_left hE,two_nsmul]
    abel
  · simp [signCochain,ha,hg]

/-- A trivializer of this local character cocycle is already fixed by
the kernel of the character. This permits moving the divisor over the
quadratic extension itself when the character is nonsplit. -/
theorem local_trivializer_fixed (D : C.M) (χ : S.G → Bool) (v : S.V) (E : C.L v)
    (h : ∀ g, C.embed v (signCochain C D χ (S.res v g)) = C.localAct v g E - E)
    (g : S.Gv v) (hg : χ (S.res v g) = false) : C.localAct v g E = E := by
  exact sub_eq_zero.mp (by simpa [signCochain,hg] using (h g).symm)

/-- The differential on divisor representatives is precisely the sum
of the two conjugates when both character bits are nontrivial. -/
theorem signed_divisor_differential {G : Type*} [AddCommGroup G] (D gD : G) (a b : Bool) :
    (if b then gD else 0) - (if a ^^ b then D else 0) + (if a then D else 0) =
      (if a && b then D + gD else if b then gD - D else 0) := by
  cases a <;> cases b <;> simp [add_comm]

/-- When the base-field radicand is a square, both possible roots are
fixed by every automorphism over that base. -/
theorem split_root_fixed {k K : Type*} [Field k] [Field K] [Algebra k K]
    {d : k} {e : K} (he : e^2 = algebraMap k K d) (hd : IsSquare d)
    (σ : K ≃ₐ[k] K) : σ e = e := by
  obtain ⟨r,hr⟩ := hd
  have h : e^2 = (algebraMap k K r)^2 := by rw [he,hr,map_mul,pow_two]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> simp [h]

#print axioms signClass_two
#print axioms sign_local_half
#print axioms local_trivializer_fixed
#print axioms signed_divisor_differential
#print axioms split_root_fixed
end
end Seven.Tower.Pairing
