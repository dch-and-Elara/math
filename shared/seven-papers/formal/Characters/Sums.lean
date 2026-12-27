import Characters.Table
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-! Signed sums over an arbitrary additive group and their integral
group-algebra universal identity. No division by the group order is used. -/

namespace Seven.Characters

open Finset
open scoped BigOperators

variable {n : ℕ}

noncomputable def characterElement (a : Cube n) : AddMonoidAlgebra ℤ (Cube n) :=
  ∑ g, AddMonoidAlgebra.single g (entry a g)

@[simp] theorem characterElement_coeff (a g : Cube n) :
    (characterElement a).coeff g = entry a g := by
  classical
  simp [characterElement, AddMonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply]

/-- The sum of the unnormalised character elements is the group order times
the basis element of the identity, integrally. -/
theorem sum_characterElement (n : ℕ) :
    (∑ a : Cube n, characterElement a) =
      AddMonoidAlgebra.single (0 : Cube n) ((2:ℤ)^n) := by
  classical
  ext g
  simp only [AddMonoidAlgebra.coeff_sum, sum_apply, characterElement_coeff, sum_entry_column,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem characterElement_mul (a b : Cube n) :
    characterElement a * characterElement b =
      if a = b then (2^n : ℤ) • characterElement a else 0 := by
  classical
  ext g
  have hcoeff : (characterElement a * characterElement b).coeff g =
      ∑ x, entry a x * entry b (-x+g) := by
    conv_lhs => rw [characterElement, sum_mul, AddMonoidAlgebra.coeff_sum]
    simp only [sum_apply, AddMonoidAlgebra.coeff_single_mul_apply, characterElement_coeff]
  have hneg (x : Cube n) : -x = x := by
    calc
      -x = -x + (x+x) := by rw [cube_add_self, add_zero]
      _ = x := by rw [← add_assoc, neg_add_cancel, zero_add]
  have hentry (x : Cube n) : entry b (-x+g) = entry b x * entry b g := by
    rw [hneg]
    exact (congrArg sign (dot_add_right b x g)).trans (sign_add _ _)
  rw [hcoeff]
  simp_rw [hentry, ← mul_assoc, ← sum_mul, rows_orthogonal]
  by_cases h : a = b
  · subst b
    simp only [ite_true]
    rw [AddMonoidAlgebra.coeff_smul_apply, characterElement_coeff, zsmul_eq_mul]
    norm_cast
  · simp [h]

section Additive

variable {A : Type*} [AddCommGroup A]

/-- Integral character sum along the group coordinate. -/
def characterNorm (v : Cube n → A) (a : Cube n) : A :=
  ∑ g, entry a g • v g

/-- Sum of the character coordinates with the transpose matrix. -/
def characterRestriction (v : Cube n → A) (g : Cube n) : A :=
  ∑ a, entry a g • v a

private theorem double_sum_smul (p q : Cube n → Cube n → ℤ) (v : Cube n → A) (i : Cube n) :
    (∑ j, p i j • (∑ k, q j k • v k)) =
      ∑ k, (∑ j, p i j * q j k) • v k := by
  simp_rw [smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_smul.symm

@[simp] theorem degree_zsmul (x : A) : (2^n : ℤ) • x = (2^n : ℕ) • x := by
  rw [← show ((2^n : ℕ) : ℤ) = (2:ℤ)^n by norm_cast, natCast_zsmul]

private theorem sum_diagonal_smul (v : Cube n → A) (i : Cube n) :
    (∑ k, (if k = i then (2:ℤ)^n else 0) • v k) = (2^n : ℕ) • v i := by
  classical
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem restriction_after_norm (v : Cube n → A) (g : Cube n) :
    characterRestriction (characterNorm v) g = (2^n : ℕ) • v g := by
  unfold characterRestriction characterNorm
  rw [double_sum_smul (fun x a ↦ entry a x) (fun a x ↦ entry a x)]
  simp_rw [columns_orthogonal, show ∀ k : Cube n, g = k ↔ k = g from fun _ ↦ eq_comm]
  exact sum_diagonal_smul v g

theorem norm_after_restriction (v : Cube n → A) (a : Cube n) :
    characterNorm (characterRestriction v) a = (2^n : ℕ) • v a := by
  unfold characterNorm characterRestriction
  rw [double_sum_smul entry (fun g b ↦ entry b g)]
  simp_rw [rows_orthogonal, show ∀ k : Cube n, a = k ↔ k = a from fun _ ↦ eq_comm]
  exact sum_diagonal_smul v a

/-- Evaluation of one character element on a family of additive action maps. -/
def signedTrace (act : Cube n → A →+ A) (a : Cube n) (t : A) : A :=
  ∑ g, entry a g • act g t

/-- Evaluating the integral group algebra on one element is additive in the
coefficients. The action-family identity at zero suffices for the total trace. -/
def groupActionEval (act : Cube n → A →+ A) (t : A) :
    AddMonoidAlgebra ℤ (Cube n) →+ A where
  toFun p := ∑ g, p.coeff g • act g t
  map_zero' := by simp
  map_add' p q := by
    simp only [AddMonoidAlgebra.coeff_add, add_apply, add_smul, sum_add_distrib]

theorem groupActionEval_single (act : Cube n → A →+ A) (t : A) (g : Cube n) (c : ℤ) :
    groupActionEval act t (AddMonoidAlgebra.single g c) = c • act g t := by
  classical
  change (∑ x, (AddMonoidAlgebra.single g c).coeff x • act x t) = _
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_smul]

theorem groupActionEval_character (act : Cube n → A →+ A) (t : A) (a : Cube n) :
    groupActionEval act t (characterElement a) = signedTrace act a t := by
  change (∑ g, (characterElement a).coeff g • act g t) = _
  simp only [characterElement_coeff, signedTrace]

theorem signed_trace_total (act : Cube n → A →+ A)
    (h0 : act 0 = AddMonoidHom.id A) (t : A) :
    ∑ a : Cube n, signedTrace act a t = (2^n : ℕ) • t := by
  simp_rw [← groupActionEval_character act t]
  rw [← map_sum, sum_characterElement, groupActionEval_single, h0, degree_zsmul]
  rfl

end Additive

section Transfer

variable {T S : Type*} [AddCommGroup T] [AddCommGroup S]

/-- Character-by-character comparison on the target where the composite is
asserted. The equations are individual signed traces and assembly of the
restriction map, without a premise about the summed composite. -/
structure TraceWitness (n : ℕ) (norms : T →+ S) (res : S →+ T) where
  action : Cube n → T →+ T
  identity_action : action 0 = AddMonoidHom.id T
  restrictionPart : Cube n → S →+ T
  restriction_sum : ∀ s, res s = ∑ a, restrictionPart a s
  character_trace : ∀ a t, restrictionPart a (norms t) = signedTrace action a t

theorem TraceWitness.composite {norms : T →+ S} {res : S →+ T}
    (W : TraceWitness n norms res) (t : T) : res (norms t) = (2^n : ℕ) • t := by
  rw [W.restriction_sum]
  simp_rw [W.character_trace]
  exact signed_trace_total W.action W.identity_action t

end Transfer

section ComponentTransfer

variable {T : Type*} [AddCommGroup T]
variable {S : Cube n → Type*} [∀ a, AddCommGroup (S a)]

/-- For potentially different character summands, a per-pair trace comparison
gives the opposite composite. The comparison map on the diagonal is the
identity, while off-diagonal comparison maps cancel from orthogonality. -/
theorem norm_after_component_restriction
    (norms : ∀ a, T →+ S a) (res : ∀ a, S a →+ T)
    (compare : ∀ a b, S b →+ S a)
    (compare_self : ∀ a, compare a a = AddMonoidHom.id (S a))
    (cross_trace : ∀ a b x, norms a (res b x) =
      ∑ g, (entry a g * entry b g) • compare a b x)
    (v : ∀ a, S a) (a : Cube n) :
    norms a (∑ b, res b (v b)) = (2^n : ℕ) • v a := by
  classical
  rw [map_sum]
  simp_rw [cross_trace, ← sum_smul, rows_orthogonal]
  rw [sum_eq_single a]
  · simp [compare_self]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end ComponentTransfer
end Seven.Characters
