import Ising.Model

namespace Ising

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def flip (s : Config V) : Config V := fun i ↦ !s i

lemma weight_flip (J : Interaction V) (s : Config V) :
    weight J 0 (flip s) = weight J 0 s := by
  unfold weight energy
  congr 1
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero, flip, spin_not]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def flipEquiv (B : Finset V) (η : Config V) : State B η ≃ State B (flip η) where
  toFun s := ⟨flip s.val, fun i hi ↦ by simp [flip, s.property i hi]⟩
  invFun s := ⟨flip s.val, fun i hi ↦ by
    have h := congrArg Bool.not (s.property i hi)
    simpa [flip] using h⟩
  left_inv s := Subtype.ext (by funext i; simp [flip])
  right_inv s := Subtype.ext (by funext i; simp [flip])

lemma pinnedMean_flip (J : Interaction V) (B : Finset V) (η : Config V)
    (f : Config V → ℝ) :
    pinnedMean J 0 B (flip η) f = pinnedMean J 0 B η (fun s ↦ f (flip s)) := by
  simp only [pinnedMean_eq_ratio]
  congr 1
  · symm
    apply Fintype.sum_equiv (flipEquiv B η)
    intro s
    change weight J 0 s.val * f (flip s.val) = weight J 0 (flip s.val) * f (flip s.val)
    rw [weight_flip]
  · symm
    apply Fintype.sum_equiv (flipEquiv B η)
    intro s
    exact (weight_flip J s.val).symm

lemma pinnedMean_spin_flip (J : Interaction V) (B : Finset V) (η : Config V) (y : V) :
    pinnedMean J 0 B (flip η) (fun s ↦ spin (s y)) =
      -pinnedMean J 0 B η (fun s ↦ spin (s y)) := by
  rw [pinnedMean_flip]
  simp [pinnedMean_eq_ratio, flip, mul_neg, sum_neg_distrib, neg_div]

theorem zeroField_mean_spin (J : Interaction V) (y : V) :
    pinnedMean J 0 ∅ (fun _ ↦ false) (fun s ↦ spin (s y)) = 0 := by
  have h := pinnedMean_spin_flip J ∅ (fun _ ↦ false) y
  rw [pinnedMean_congr J 0 ∅ (s := flip (fun _ ↦ false)) (t := fun _ ↦ false)
    (by simp [Agrees])] at h
  linarith

theorem corr_eq_plus (J : Interaction V) (x y : V) :
    corr J x y = pinnedMean J 0 {x} (fun _ ↦ true) (fun s ↦ spin (s y)) := by
  let μ := gibbs J 0 ∅ (fun _ ↦ false)
  let F : State (∅ : Finset V) (fun _ ↦ false) → ℝ := fun s ↦ spin (s.val x)
  let G : State (∅ : Finset V) (fun _ ↦ false) → ℝ := fun s ↦ spin (s.val y)
  let c := pinnedMean J 0 {x} (fun _ ↦ true) (fun s ↦ spin (s y))
  have hF : μ.project (observe {x}) F = F := by
    apply μ.project_reproduces _ (gibbs_pos J 0 ∅ _)
    intro s t h
    exact congrArg spin ((observe_eq_iff {x} s t).mp h x (mem_singleton_self x))
  have hG s : μ.project (observe {x}) G s = F s * c := by
    change (gibbs J 0 ∅ (fun _ ↦ false)).project (observe {x})
      (fun t ↦ spin (t.val y)) s = F s * c
    rw [project_gibbs J 0 {x} s (fun t ↦ spin (t y))]
    simp only [empty_union]
    cases hx : s.val x with
    | false =>
      rw [pinnedMean_congr J 0 {x} (t := flip (fun _ ↦ true)) (by simp [Agrees, flip, hx])]
      rw [pinnedMean_spin_flip]
      simp [F, hx, spin, c]
    | true =>
      rw [pinnedMean_congr J 0 {x} (t := fun _ ↦ true) (by simp [Agrees, hx])]
      simp [F, hx, spin, c]
  change μ.mean (fun s ↦ F s * G s) = c
  calc
    _ = μ.mean (fun s ↦ G s * μ.project (observe {x}) F s) := by
      rw [hF]
      simp only [mul_comm]
    _ = μ.mean (fun s ↦ F s * μ.project (observe {x}) G s) :=
      μ.project_symm _ (gibbs_pos J 0 ∅ _) G F
    _ = μ.mean (fun _ ↦ c) := by
      congr 1
      funext s
      rw [hG, ← mul_assoc, ← pow_two]
      simp [F]
    _ = c := μ.mean_const c

theorem zeroField_pin_difference (J : Interaction V) (x y : V) :
    pinnedMean J 0 {x} (fun _ ↦ true) (fun s ↦ spin (s y)) -
      pinnedMean J 0 {x} (fun _ ↦ false) (fun s ↦ spin (s y)) = 2 * corr J x y := by
  rw [corr_eq_plus]
  have h := pinnedMean_spin_flip J {x} (fun _ ↦ true) y
  change pinnedMean J 0 {x} (fun _ ↦ false) _ = _ at h
  rw [h]
  ring

end Ising
