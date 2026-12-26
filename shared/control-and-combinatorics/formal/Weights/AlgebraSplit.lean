import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace Journal.Weights

variable (K G : Type*) [Field K] [AddCommGroup G]

abbrev Characters := Multiplicative G →* Kˣ

/-- Linear extension of a character to an algebra map on the group algebra. -/
noncomputable def characterEval (χ : Characters K G) : AddMonoidAlgebra K G →ₐ[K] K :=
  AddMonoidAlgebra.lift K K G ((Units.coeHom K).comp χ)

theorem characterEval_injective : Function.Injective (characterEval K G) := by
  intro χ ψ he
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simpa [characterEval, AddMonoidAlgebra.lift_single] using
    DFunLike.congr_fun he (AddMonoidAlgebra.single g.toAdd (1 : K))

/-- Fourier evaluation is a product decomposition when the field has enough
    roots of unity. The character evaluations are independent and their number
    equals the dimension of the group algebra. -/
noncomputable def splitWeightAlgebra [Finite G]
    [HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G))] :
    AddMonoidAlgebra K G ≃ₐ[K] (Characters K G → K) := by
  classical
  let ev : AddMonoidAlgebra K G →ₐ[K] (Characters K G → K) := AlgHom.pi (characterEval K G)
  let b₀ := AddMonoidAlgebra.basis G K
  let : Module.Finite K (AddMonoidAlgebra K G) := Module.Finite.of_basis b₀
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) K).some
  let : Finite (Characters K G) := Finite.of_equiv (Multiplicative G) e.toEquiv.symm
  let : Fintype (Characters K G) := Fintype.ofFinite _
  have hcard : Fintype.card (Characters K G) = Module.finrank K (AddMonoidAlgebra K G) := by
    rw [← Nat.card_eq_fintype_card, Module.finrank_eq_nat_card_basis b₀]
    exact Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd)
  let l := fun χ => (characterEval K G χ).toLinearMap
  have hl : LinearIndependent K l :=
    (linearIndependent_algHom_toLinearMap' K (AddMonoidAlgebra K G) K).comp
      (characterEval K G) (characterEval_injective K G)
  let b := basisOfLinearIndependentOfCardEqFinrank' l hl (hcard.trans Subspace.dual_finrank_eq.symm)
  have hspan : Submodule.span K (Set.range l) = ⊤ := by
    rw [← coe_basisOfLinearIndependentOfCardEqFinrank' l hl
      (hcard.trans Subspace.dual_finrank_eq.symm)]
    exact b.span_eq
  have hinj : Function.Injective ev := by
    intro x y he
    apply Module.eval_apply_injective K
    apply LinearMap.ext_on_range hspan
    intro χ
    exact congrFun he χ
  have hsurj : Function.Surjective ev := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ev.toLinearMap) ?_).mp hinj
    rw [Module.finrank_fintype_fun_eq_card, hcard]
  exact AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩

theorem exponent_cast_ne_zero_of_card_cast_ne_zero [Finite G]
    (h : (Nat.card G : K) ≠ 0) : (Monoid.exponent (Multiplicative G) : K) ≠ 0 := by
  obtain ⟨n, hn⟩ := Group.exponent_dvd_nat_card (G := Multiplicative G)
  have hn' : Nat.card G = Monoid.exponent (Multiplicative G) * n :=
    (Nat.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)).symm.trans hn
  intro hz
  apply h
  rw [hn', Nat.cast_mul, hz, zero_mul]

/-- In an algebraically closed field, the group order being nonzero is enough. -/
noncomputable def splitWeightAlgebra_of_card_ne_zero [Finite G] [IsAlgClosed K]
    (h : (Nat.card G : K) ≠ 0) : AddMonoidAlgebra K G ≃ₐ[K] (Characters K G → K) := by
  let : NeZero (Monoid.exponent (Multiplicative G) : K) := ⟨exponent_cast_ne_zero_of_card_cast_ne_zero K G h⟩
  exact splitWeightAlgebra K G

end Journal.Weights

#print axioms Journal.Weights.characterEval_injective
#print axioms Journal.Weights.splitWeightAlgebra
#print axioms Journal.Weights.splitWeightAlgebra_of_card_ne_zero
