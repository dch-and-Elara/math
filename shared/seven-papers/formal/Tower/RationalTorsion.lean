import Tower.KummerComplex
import Tower.NormBranch
import Descent.GlobalKummer

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.Norm Seven.Tower.RationalSites Polynomial
noncomputable section

abbrev factor (a : Side) (d : ℚ) := monicQuartic a (C d) X

/-- Over a rational branch, the other four branch bits are free.
A Galois-invariant choice is therefore a rational monic divisor. -/
structure BranchBits (a : Side) (d : ℚ) (M : Type) [AddCommGroup M] where
  bits : Two M ≃ {u : ℚ[X] // u.Monic ∧ u ∣ factor a d}

variable {a : Side} {d : ℚ}

lemma mono (a : Side) {d : ℚ} (hd : d ≠ 0) : (factor a d).Monic := by
  rw [factor,← monic_factor_minpoly a d hd]
  exact minpoly.monic (IsIntegral.of_finite ℚ _)

lemma full (a : Side) {d : ℚ} (hd : d ≠ 0) (u : ℚ[X]) (hm : u.Monic)
    (h : u ∣ factor a d) : u = 1 ∨ u = factor a d := by
  have hi : Irreducible (factor a d) := by
    rw [factor,← monic_factor_minpoly a d hd]
    exact minpoly.irreducible (IsIntegral.of_finite ℚ _)
  obtain ⟨v,hv⟩ := h
  rcases hi.isUnit_or_isUnit hv with e|e
  · exact .inl (hm.eq_one_of_isUnit e)
  have h' := eq_of_monic_of_dvd_of_natDegree_le hm (mono a hd)
    (show u ∣ factor a d from ⟨v,hv⟩)
    (by rw [hv,natDegree_mul hm.ne_zero e.ne_zero,natDegree_eq_zero_of_isUnit e,Nat.add_zero])
  exact .inr h'.symm

theorem bit_count {M : Type} [AddCommGroup M] (D : BranchBits a d M) (hd : d ≠ 0) :
    Nat.card (Two M) = 2 := by
  have ne : factor a d ≠ 1 := by
    rw [factor,← monic_factor_minpoly a d hd]
    intro h
    have hg := scaled_theta_degree a d hd
    rw [h,natDegree_one] at hg
    contradiction
  let f : Bool → {u : ℚ[X] // u.Monic ∧ u ∣ factor a d} := fun b =>
    if b then ⟨_,mono a hd,dvd_refl _⟩ else ⟨1,monic_one,one_dvd _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v e
      have h := congrArg Subtype.val e
      cases u <;> cases v <;> simp [f,ne,Ne.symm ne] at h ⊢
    · rintro ⟨u,hm,h⟩
      rcases full a hd u hm h with rfl | rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  rw [Nat.card_congr D.bits,← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card]
  rfl

def exactTwist {C : Coeff rational} (h : Compatible C)
    [Module.Finite ℤ (Points C)] (D : BranchBits a d (Points C)) (hd : d ≠ 0) :=
  exactSequence h (bit_count D hd)

end
#print axioms bit_count
#print axioms exactTwist
end Seven.Tower.Ambient
