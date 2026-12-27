import Affine.GroupedMoment

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {I A B : Type*} [Fintype I] [DecidableEq I]
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
set_option linter.unusedSectionVars false

def factorEquiv (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mean_factors (f : (I → A × B) → ℝ) :
    (𝔼 x, f x) = 𝔼 u : I → A, 𝔼 v : I → B, f (fun i => (u i,v i)) := by
  rw [← mean_prod (fun p : (I → A) × (I → B) => f (fun i => (p.1 i,p.2 i)))]
  exact Fintype.expect_equiv (factorEquiv I A B) _ _ (fun _ => rfl)

theorem mean_coordinate (i : I) (f : A → ℝ) :
    (𝔼 x : I → A, f (x i)) = 𝔼 a, f a := by
  let t : ({i} : Finset I) := ⟨i,mem_singleton_self i⟩
  let e : (({i} : Finset I) → A) ≃ A := Equiv.ofBijective (fun z => z t)
    ⟨fun _ _ h => funext fun j => (Subsingleton.elim j t) ▸ h,
      fun a => ⟨fun _ => a,rfl⟩⟩
  have h := Fintype.expect_equiv (nativeSplit (R := A) {i}) _
    (fun p => f (p.1 t)) (fun _ => rfl)
  rw [mean_prod] at h
  simp only [Fintype.expect_const] at h
  exact h.trans (Fintype.expect_equiv e _ _ (fun _ => rfl))

def factorSignal (H k : (I → A) → ℝ) (c : B → ℝ) (j : I) (x : I → A × B) : ℝ :=
  H (fun i => (x i).1) + k (fun i => (x i).1) * c (x j).2

theorem posterior_factorSignal (H k : (I → A) → ℝ) (c : B → ℝ)
    (hc : (𝔼 b, c b) = 0) (J : Finset I) (j : I) (x : I → A × B) :
    posterior J (factorSignal H k c j) x =
      posterior J H (fun i => (x i).1) +
        posterior J k (fun i => (x i).1) * (if j ∈ J then c (x j).2 else 0) := by
  rw [posterior_splice, mean_factors]
  simp only [factorSignal]
  have h (u : I → A) (v : I → B) (i : I) :
      (splice J x (fun l => (u l,v l)) i).1 = splice J (fun l => (x l).1) u i ∧
      (splice J x (fun l => (u l,v l)) i).2 = splice J (fun l => (x l).2) v i := by
    by_cases hi : i ∈ J <;> simp [splice, hi]
  simp_rw [(fun u v => funext fun i => (h u v i).1), (fun u v => (h u v j).2)]
  simp_rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have he : (𝔼 v : I → B, c (splice J (fun l => (x l).2) v j)) =
      if j ∈ J then c (x j).2 else 0 := by
    by_cases hj : j ∈ J
    · simp [splice, hj]
    · simp [splice, hj, mean_coordinate, hc]
  rw [he, ← expect_mul, ← posterior_splice, ← posterior_splice]

/-- Grouped observation of a centered factor signal. -/
theorem energy_factorSignal (H k : (I → A) → ℝ) (c : B → ℝ)
    (hc : (𝔼 b, c b) = 0) (J : Finset I) (j : I) :
    energy J (factorSignal H k c j) =
      energy J H + if j ∈ J then energy J k * (𝔼 b, c b ^ 2) else 0 := by
  unfold energy revealEval
  simp_rw [posterior_factorSignal H k c hc, mean_factors]
  by_cases hj : j ∈ J
  · simp only [hj, ite_true]
    have h (u : I → A) :
        (𝔼 v : I → B, (posterior J H u + posterior J k u * c (v j))^2) =
          posterior J H u ^ 2 + posterior J k u ^ 2 * (𝔼 b, c b ^ 2) := by
      simp_rw [add_sq, mul_assoc, mul_pow, expect_add_distrib]
      simp only [← mul_expect, Fintype.expect_const, mean_coordinate, hc, mul_zero, add_zero]
      rw [mean_coordinate j (fun b => c b ^ 2)]
    simp_rw [h, expect_add_distrib, ← expect_mul]
  · simp [hj]

theorem signal_energy_difference (H k : (I → A) → ℝ) (c : B → ℝ)
    (hc : (𝔼 b, c b) = 0) (J : Finset I) (i j : I) :
    energy J (factorSignal H k c j) - energy J (factorSignal H k c i) =
      ((if j ∈ J then 1 else 0) - (if i ∈ J then 1 else 0)) *
        energy J k * (𝔼 b, c b ^ 2) := by
  rw [energy_factorSignal H k c hc, energy_factorSignal H k c hc]
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [hi,hj]

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.energy_factorSignal
