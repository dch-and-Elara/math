import Quantum.Tensor
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators ComplexConjugate Matrix
open Matrix
set_option linter.unusedSectionVars false

namespace Quantum

section Graph

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hilbert–Schmidt perpendicular, as a complex submodule. -/
def perp (S : Submodule ℂ (Sq ι)) : Submodule ℂ (Sq ι) where
  carrier := {A | ∀ D ∈ S, hs D A = 0}
  zero_mem' := by simp [hs]
  add_mem' {A B} hA hB D hD := by
    change hs D (A + B) = 0
    have h : hs D A + hs D B = 0 := by rw [hA D hD, hB D hD, add_zero]
    simpa [hs, mul_add, Finset.sum_add_distrib] using h
  smul_mem' c A hA D hD := by
    change (∑ i, ∑ j, conj (D i j) * (c * A i j)) = 0
    simpa only [hs, Finset.mul_sum, mul_left_comm (conj _), mul_zero] using
      congrArg (c * ·) (hA D hD)

@[simp] theorem mem_perp {S : Submodule ℂ (Sq ι)} {A : Sq ι} :
    A ∈ perp S ↔ ∀ D ∈ S, hs D A = 0 := Iff.rfl

theorem hs_eq_trace (D A : Sq ι) : hs D A = trace (Dᴴ * A) := by
  simp only [hs, trace, diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem hs_congruence (D A P : Sq ι) : hs D (P * A * Pᴴ) = hs (Pᴴ * D * P) A := by
  simp only [hs_eq_trace, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← mul_assoc Dᴴ (P * A), trace_mul_comm _ Pᴴ]
  simp only [mul_assoc]

/-- A product graph is the complex span of its simple product matrices. -/
def power [Fintype κ] (S : Submodule ℂ (Sq ι)) : Submodule ℂ (Sq (κ → ι)) :=
  Submodule.span ℂ (Set.range fun A : κ → S => tensor fun k => (A k : Sq ι))

theorem mem_perp_power [Fintype κ] [DecidableEq κ]
    {S : Submodule ℂ (Sq ι)} {A : Sq (κ → ι)} :
    A ∈ perp (power (κ := κ) S) ↔
      ∀ D : κ → S, hs (tensor fun k => (D k : Sq ι)) A = 0 := by
  constructor
  · intro h D
    exact h _ (Submodule.subset_span ⟨D, rfl⟩)
  · intro h D hD
    induction hD using Submodule.span_induction with
    | mem D hD =>
      obtain ⟨B, rfl⟩ := hD
      exact h B
    | zero => simp [hs]
    | add B C _ _ hB hC =>
      have h : hs B A + hs C A = 0 := by rw [hB, hC, add_zero]
      simpa [hs, add_mul, Finset.sum_add_distrib] using h
    | smul c B _ hB =>
      simpa [hs, mul_assoc, ← Finset.mul_sum] using congrArg (conj c * ·) hB

theorem tensor_mul [Fintype κ] [DecidableEq κ] (A B : κ → Sq ι) :
    tensor A * tensor B = tensor (fun k => A k * B k) := by
  ext i j
  simp only [Matrix.mul_apply, tensor, ← Finset.prod_mul_distrib, Fintype.prod_sum]

@[simp] theorem tensor_one [Fintype κ] [DecidableEq κ] :
    tensor (fun _ : κ => (1 : Sq ι)) = (1 : Sq (κ → ι)) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensor]
  · obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by simpa [funext_iff] using h
    rw [one_apply_ne h, tensor]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (one_apply_ne hk)

@[simp] theorem tensor_adjoint [Fintype κ] (A : κ → Sq ι) :
    (tensor A)ᴴ = tensor (fun k => (A k)ᴴ) := by
  ext i j
  simp [tensor, Matrix.conjTranspose_apply]

theorem hs_tensor [Fintype κ] [DecidableEq κ] (A B : κ → Sq ι) :
    hs (tensor A) (tensor B) = ∏ k, hs (A k) (B k) := by
  simp only [hs, tensor, map_prod, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem tensor_mulVec [Fintype κ] [DecidableEq κ] (A : κ → Sq ι) (x : κ → ι → ℂ) :
    tensor A *ᵥ (fun i => ∏ k, x k (i k)) = fun i => ∏ k, (A k *ᵥ x k) (i k) := by
  funext i
  simp only [mulVec, dotProduct, tensor, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem outer_congruence (P : Sq ι) (x y : ι → ℂ) :
    P * outer x y * Pᴴ = outer (P *ᵥ x) (P *ᵥ y) := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.conjTranspose_apply, mulVec, dotProduct,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    have h : star (P j k) = conj (P j k) := rfl
    rw [h]
    ring

/-- The original constant-diagonal graph. -/
def graphZero (ι : Type*) : Submodule ℂ (Sq ι) where
  carrier := {A | ∀ i j, A i i = A j j}
  zero_mem' := by simp
  add_mem' {A B} hA hB i j := by
    change A i i + B i i = A j j + B j j
    rw [hA i j, hB i j]
  smul_mem' c A hA i j := by
    change c * A i i = c * A j j
    rw [hA i j]

@[simp] theorem mem_graphZero {D : Sq ι} :
    D ∈ graphZero ι ↔ ∀ i j, D i i = D j j := Iff.rfl

theorem one_mem_graphZero : (1 : Sq ι) ∈ graphZero ι := by simp

theorem single_mem_graphZero (i j : ι) (h : i ≠ j) :
    single i j (1 : ℂ) ∈ graphZero ι := by
  intro a b
  have hz (k : ι) : single i j (1 : ℂ) k k = 0 := by
    by_cases e : i = k
    · subst k
      simp [single, Ne.symm h]
    · simp [single, e]
  rw [hz, hz]

theorem mem_perp_graphZero_iff {A : Sq ι} :
    A ∈ perp (graphZero ι) ↔ (∀ i j, i ≠ j → A i j = 0) ∧ trace A = 0 := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · simpa [hs_eq_trace, conjTranspose_single, trace_single_mul] using
        h _ (single_mem_graphZero i j hij)
    · simpa [hs_eq_trace] using h _ one_mem_graphZero
  · rintro ⟨hd, ht⟩ D hD
    cases isEmpty_or_nonempty ι with
    | inl h =>
      let _ := h
      simp [hs]
    | inr h =>
      let a : ι := Classical.choice h
      unfold hs
      have hsum (i : ι) : (∑ j, conj (D i j) * A i j) = conj (D a a) * A i i := by
        rw [Finset.sum_eq_single i]
        · rw [hD i a]
        · intro j _ hj
          simp [hd i j (Ne.symm hj)]
        · simp
      simp only [hsum, ← Finset.mul_sum]
      change conj (D a a) * trace A = 0
      rw [ht, mul_zero]

theorem supportTest_mem_power [Fintype κ] [DecidableEq κ] (a b : κ → ι) :
    supportTest a b ∈ power (graphZero ι) := by
  let D (k : κ) : graphZero ι :=
    ⟨if a k = b k then 1 else single (a k) (b k) 1, by
      split
      · exact one_mem_graphZero
      · exact single_mem_graphZero _ _ (by assumption)⟩
  apply Submodule.subset_span
  refine ⟨D, ?_⟩
  ext i j
  unfold supportTest
  have he (k : κ) : (D k : Sq ι) (i k) (j k) =
      if (if a k = b k then i k = j k else i k = a k ∧ j k = b k) then 1 else 0 := by
    by_cases h : a k = b k
    · simp [D, h, Matrix.one_apply]
    · simp [D, h, single, eq_comm]
  simp only [tensor, he]
  split_ifs with h
  · simp [h]
  · obtain ⟨k, hk⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem no_outer_perp_power_zero [Fintype κ] [DecidableEq κ]
    {x y : (κ → ι) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    outer x y ∉ perp (power (κ := κ) (graphZero ι)) := by
  intro h
  obtain ⟨a,b,hab⟩ := supportTest_detects x y hx hy
  exact hab (h _ (supportTest_mem_power a b))

end Graph

end Quantum

#print axioms Quantum.no_outer_perp_power_zero
