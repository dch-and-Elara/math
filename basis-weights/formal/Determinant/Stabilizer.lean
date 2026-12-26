import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Pi

namespace Journal.Determinant

open scoped BigOperators

variable {K I : Type*} [Field K]

/-- The unital algebra of multipliers preserving a subspace of the split algebra. -/
def stabilizer (D : Submodule K (I → K)) : Subalgebra K (I → K) where
  carrier := {a | ∀ x ∈ D, a * x ∈ D}
  mul_mem' ha hb x hx := by rw [mul_assoc]; exact ha _ (hb x hx)
  add_mem' ha hb x hx := by rw [add_mul]; exact D.add_mem (ha x hx) (hb x hx)
  algebraMap_mem' c x hx := by
    change (fun i => c * x i) ∈ D
    exact D.smul_mem c hx

@[simp] theorem mem_stabilizer {D : Submodule K (I → K)} {a : I → K} :
    a ∈ stabilizer D ↔ ∀ x ∈ D, a * x ∈ D := Iff.rfl

/-- The original scalar-stabilizer equality is equivalent to requiring every stabilizing
multiplier to be constant, because constant functions always stabilize the subspace. -/
theorem stabilizer_eq_scalars_iff (D : Submodule K (I → K)) :
    (↑(stabilizer D) : Set (I → K)) = {a | ∃ t : K, a = fun _ => t} ↔
      ∀ a ∈ stabilizer D, ∃ t : K, a = fun _ => t := by
  constructor
  · intro h a ha
    change a ∈ (↑(stabilizer D) : Set (I → K)) at ha
    rw [h] at ha
    exact ha
  · intro h
    ext a
    constructor
    · exact h a
    · rintro ⟨t, rfl⟩
      exact (stabilizer D).algebraMap_mem t

/-- The idempotent with value one on the true coordinates of a Boolean function. -/
def coordinateMask (b : I → Bool) : I → K := fun i => if b i then 1 else 0

/-- A nonconstant element of a split subalgebra produces a nonconstant coordinate mask. -/
theorem exists_separating_mask [Fintype I] (S : Subalgebra K (I → K))
    {a : I → K} (ha : a ∈ S) {i j : I} (hij : a i ≠ a j) :
    ∃ b : I → Bool, b i = true ∧ b j = false ∧ coordinateMask b ∈ S := by
  classical
  let b : I → Bool := fun k => decide (a k = a i)
  let T := Finset.univ.filter fun k => a k ≠ a i
  let factor (k : I) : I → K :=
    algebraMap K (I → K) ((a i - a k)⁻¹) * (a - algebraMap K (I → K) (a k))
  have hfactor (k : I) : factor k ∈ S :=
    S.mul_mem (S.algebraMap_mem _) (S.sub_mem ha (S.algebraMap_mem _))
  have hprod : (∏ k ∈ T, factor k) ∈ S := S.prod_mem fun k _ => hfactor k
  have heq : (∏ k ∈ T, factor k) = coordinateMask (K := K) b := by
    funext l
    rw [Finset.prod_apply (M := fun _ : I => K)]
    by_cases hl : a l = a i
    · have hone (k : I) (hk : k ∈ T) : factor k l = 1 := by
        have hki : a k ≠ a i := (Finset.mem_filter.mp hk).2
        change (a i - a k)⁻¹ * (a l - a k) = 1
        rw [hl, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hki))]
      simp [coordinateMask, b, hl, Finset.prod_eq_one hone]
    · have hlt : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
      have hzero : factor l l = 0 := by
        change (a i - a l)⁻¹ * (a l - a l) = 0
        simp
      simp only [coordinateMask, b, hl, decide_false, Bool.false_eq_true, ite_false]
      exact Finset.prod_eq_zero hlt hzero
  exact ⟨b, by simp [b], by simp [b, Ne.symm hij], heq ▸ hprod⟩

#print axioms exists_separating_mask

end Journal.Determinant
