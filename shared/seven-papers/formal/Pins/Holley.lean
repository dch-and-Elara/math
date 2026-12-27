import Ising.Upper

namespace Ising
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite Holley and Strassen on the unpinned coordinates. The two copies
of the Boolean lattice have prescribed values on C. -/
def FiniteHolley (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (C : Finset V) (s t : Config V), (∀ i ∈ C, s i = true → t i = true) →
    ∀ (μ : Law (State C s)) (ν : Law (State C t)),
    (∀ u, 0 < μ.mass u) → (∀ u, 0 < ν.mass u) →
    (∀ x : State C s, ∀ y : State C t, ∃ l : State C s, ∃ h : State C t,
      (∀ i, l.val i = (x.val i && y.val i)) ∧
      (∀ i, h.val i = (x.val i || y.val i)) ∧
      μ.mass x * ν.mass y ≤ μ.mass l * ν.mass h) →
    ∃ π : Law (State C s × State C t),
      (∀ f : State C s → ℝ, π.mean (fun u ↦ f u.1) = μ.mean f) ∧
      (∀ f : State C t → ℝ, π.mean (fun u ↦ f u.2) = ν.mean f) ∧
      (∀ u, 0 < π.mass u → ∀ i, u.1.val i = true → u.2.val i = true)

lemma spin_product (a b c d : Bool) (J : ℝ) (hn : 0 ≤ J) :
    J*spin a*spin c + J*spin b*spin d ≤
    J*spin (a && b)*spin (c && d) + J*spin (a || b)*spin (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin] <;> linarith

omit [DecidableEq V] in
theorem energy_lattice (J : Interaction V) (g : V → ℝ) (x y : Config V) :
    energy J g x + energy J g y ≤ energy J g (fun i => x i && y i) +
      energy J g (fun i => x i || y i) := by
  unfold energy
  rw [add_add_add_comm,add_add_add_comm (_/2) _ (_/2) _]
  apply add_le_add
  · rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum (fun j _ => spin_product _ _ _ _ _ (J.nonneg i j))
  · rw [← sum_add_distrib,← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,add_comm]

theorem boundary_of_holley (H : FiniteHolley V) (J : Interaction V) :
    MonotoneBoundaryCoupling J := by
  intro g C s t ord
  apply H C s t ord _ _ (gibbs_pos _ _ _ _) (gibbs_pos _ _ _ _)
  intro x y
  have lo (i : V) (hi : i ∈ C) : (x.val i && y.val i) = s i := by
    rw [x.property i hi,y.property i hi]
    cases e : s i
    · simp
    · simp [ord i hi e]
  have up (i : V) (hi : i ∈ C) : (x.val i || y.val i) = t i := by
    rw [x.property i hi,y.property i hi]
    cases e : s i
    · simp
    · simp [ord i hi e]
  refine ⟨⟨_,lo⟩,⟨_,up⟩,fun _ => rfl,fun _ => rfl,?_⟩
  simp only [gibbs,Law.normalize,div_mul_div_comm]
  apply div_le_div_of_nonneg_right
  · unfold weight
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (energy_lattice J g x.val y.val)
  · exact mul_nonneg (sum_nonneg (fun _ _ => (Real.exp_pos _).le))
      (sum_nonneg (fun _ _ => (Real.exp_pos _).le))

theorem field_bound {B : Finset V} {η : Config V} (H : FiniteHolley V)
    (J : Interaction V) (hd : DSS J) (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ) :
    jointClue (gibbs J g B η) q f ≤ min 1 (δ * matrixNorm (correlationMatrix J)) :=
  ising_delta_clue J hd (boundary_of_holley H J) g q f hδ hmax

#print axioms energy_lattice
#print axioms boundary_of_holley
#print axioms field_bound
end Ising
