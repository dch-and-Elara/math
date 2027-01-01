import Wild.Stabilizer
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Finite.Basic
open Module LinearMap Polynomial IntermediateField
open scoped IntermediateField
noncomputable section

namespace Wild.Inseparable
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 900000

theorem derivation_of_generator {p : ℕ} [CharP K p] (hd : finrank K L = p)
    (x : L) (hx : K⟮x⟯ = ⊤) (a : K) (ha : algebraMap K L a = x ^ p) :
    ∃ d : Derivation K L L, d x = 1 := by
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hp : p ≠ 0 := hd ▸ (finrank_pos (R := K) (M := L)).ne'
  have hs : Function.Surjective (aeval (R := K) x) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact (adjoin_simple_eq_top_iff_of_isAlgebraic hi.isAlgebraic).mp hx
  have hmin : (X ^ p - C a) = minpoly K x := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C a hp) (minpoly.dvd K x (by simp [ha]))
    rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hi, hx,
      IntermediateField.finrank_top', hd]
  have zero : ∀ f : K[X], aeval x f = 0 → aeval x (derivative' f) = 0 := by
    intro f hf
    have hdiv : X ^ p - C a ∣ f := hmin.symm ▸ minpoly.dvd K x hf
    obtain ⟨g, rfl⟩ := hdiv
    simp [derivative'_apply, derivative_X_pow, ha]
  refine ⟨Derivation.liftOfSurjective hs zero, ?_⟩
  have hh := Derivation.liftOfSurjective_apply hs zero (X : K[X])
  simpa [derivative'_apply] using hh

variable (p : ℕ) [Fact p.Prime]
abbrev RF := RatFunc (ZMod p)
abbrev Base := IntermediateField.adjoin (ZMod p) ({(RatFunc.X : RF p) ^ p} : Set (RF p))

theorem degree : finrank (Base p) (RF p) = p := by
  change finrank (↥(ZMod p)⟮(RatFunc.X : RF p) ^ p⟯) (RF p) = p
  rw [RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_pow, natDegree_one,
    max_eq_left (Nat.zero_le _)]

instance finiteDegree : FiniteDimensional (Base p) (RF p) :=
  FiniteDimensional.of_finrank_pos ((degree p).symm ▸ (Fact.out : p.Prime).pos)

theorem variable_pow :
    (RatFunc.X : RF p) ^ p ∈ (algebraMap (Base p) (RF p)).range :=
  ⟨⟨_, mem_adjoin_simple_self (ZMod p) ((RatFunc.X : RF p) ^ p)⟩, rfl⟩

theorem purely : IsPurelyInseparable (Base p) (RF p) := by
  rw [isPurelyInseparable_iff_pow_mem (Base p) p]
  intro y
  refine ⟨1, ?_⟩
  rw [pow_one]
  have hy : y ∈ (↥(Base p))⟮(RatFunc.X : RF p)⟯ := by
    rw [RatFunc.IntermediateField.adjoin_X]
    trivial
  change y ^ p ∈ (⊥ : IntermediateField (Base p) (RF p))
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact variable_pow p
  | algebraMap a => exact pow_mem (IntermediateField.algebraMap_mem _ _) _
  | add x y _ _ a b => rw [add_pow_char]; exact add_mem a b
  | inv x _ a => rw [inv_pow]; exact inv_mem a
  | mul x y _ _ a b => rw [mul_pow]; exact mul_mem a b

theorem exists_derivative :
    ∃ d : Derivation (Base p) (RF p) (RF p), d RatFunc.X = 1 := by
  obtain ⟨a, ha⟩ := variable_pow p
  exact derivation_of_generator (degree p) _ (RatFunc.IntermediateField.adjoin_X _) a ha

def dt := (exists_derivative p).choose

theorem dt_X : dt p RatFunc.X = 1 := (exists_derivative p).choose_spec
end Wild.Inseparable
