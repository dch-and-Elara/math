import Ising.Cube
import Ising.ZeroField

namespace Ising

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The one infinite-coordinate perturbation case of Ding–Song–Sun 1.1, (1.3).
The background is finite off C, takes the indicated infinite signs on C,
and x is outside C. The perturbation is +∞ at x and zero elsewhere. -/
def DSS (J : Interaction V) : Prop :=
  ∀ (g : V → ℝ) (C : Finset V) (η : Config V) (x y : V), x ∉ C →
    pinnedMean J g (insert x C) (Function.update η x true) (fun t ↦ spin (t y)) -
      pinnedMean J g (insert x C) (Function.update η x false) (fun t ↦ spin (t y)) ≤
    pinnedMean J 0 {x} (fun _ ↦ true) (fun t ↦ spin (t y)) -
      pinnedMean J 0 {x} (fun _ ↦ false) (fun t ↦ spin (t y))

/-- Ordered pinned Gibbs laws admit a monotone coupling by Holley and Strassen.
The two expectation equalities are the two marginal identities. -/
def MonotoneBoundaryCoupling (J : Interaction V) : Prop :=
  ∀ (g : V → ℝ) (C : Finset V) (s t : Config V),
    (∀ i ∈ C, s i = true → t i = true) →
    ∃ π : Law (State C s × State C t),
      (∀ f : State C s → ℝ, π.mean (fun u ↦ f u.1) = (gibbs J g C s).mean f) ∧
      (∀ f : State C t → ℝ, π.mean (fun u ↦ f u.2) = (gibbs J g C t).mean f) ∧
      (∀ u, 0 < π.mass u → ∀ i, u.1.val i = true → u.2.val i = true)

private lemma spin_difference {a b : Bool} (h : a = true → b = true) :
    spin b - spin a = 2 * (if a ≠ b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [spin] at *

private lemma mismatch_mean {g : V → ℝ} {J : Interaction V} {C : Finset V} {s t : Config V}
    (π : Law (State C s × State C t))
    (h1 : ∀ f : State C s → ℝ, π.mean (fun u ↦ f u.1) = (gibbs J g C s).mean f)
    (h2 : ∀ f : State C t → ℝ, π.mean (fun u ↦ f u.2) = (gibbs J g C t).mean f)
    (hm : ∀ u, 0 < π.mass u → ∀ i, u.1.val i = true → u.2.val i = true) (y : V) :
    2 * π.mean (fun u ↦ if u.1.val y ≠ u.2.val y then (1 : ℝ) else 0) =
      pinnedMean J g C t (fun u ↦ spin (u y)) - pinnedMean J g C s (fun u ↦ spin (u y)) := by
  rw [← π.mean_smul, pinnedMean, pinnedMean, ← h1, ← h2, ← π.mean_sub]
  apply sum_congr rfl
  intro u _
  dsimp only
  by_cases hp : 0 < π.mass u
  · rw [spin_difference (hm u hp y)]
  · have hzero := le_antisymm (le_of_not_gt hp) (π.nonneg u)
    rw [hzero, zero_mul, zero_mul]

theorem corr_nonneg (J : Interaction V) (hc : MonotoneBoundaryCoupling J) (x y : V) :
    0 ≤ corr J x y := by
  obtain ⟨π, h1, h2, hm⟩ := hc 0 {x} (fun _ ↦ false) (fun _ ↦ true) (by simp)
  have h := mismatch_mean (g := 0) (J := J) π h1 h2 hm y
  rw [zeroField_pin_difference] at h
  have hn : 0 ≤ π.mean (fun u ↦ if u.1.val y ≠ u.2.val y then (1 : ℝ) else 0) :=
    sum_nonneg fun u _ ↦ mul_nonneg (π.nonneg u) (by dsimp only; split <;> norm_num)
  linarith

variable {B : Finset V} {η : Config V}

private lemma dss_adj (J : Interaction V) (hd : DSS J) (g : V → ℝ)
    {U : Finset V} {s t : State B η} {x : V} (hx : x ∈ U) (h : Adj x s t)
    (hs : s.val x = false) (ht : t.val x = true) (y : V) :
    pinnedMean J g (B ∪ U) t.val (fun u ↦ spin (u y)) -
      pinnedMean J g (B ∪ U) s.val (fun u ↦ spin (u y)) ≤ 2 * corr J x y := by
  let C := (B ∪ U).erase x
  have hC : insert x C = B ∪ U := insert_erase (mem_union_right _ hx)
  have hp (u : State B η) (hu : Adj x s u) :
      Agrees (B ∪ U) (Function.update s.val x (u.val x)) u.val := by
    intro i _
    by_cases hi : i = x
    · subst i; simp
    · simpa [Function.update_of_ne hi] using hu i hi
  have hd' := hd g C s.val x y (notMem_erase x _)
  rw [hC, ← ht, pinnedMean_congr J g _ (hp t h), ← hs,
    pinnedMean_congr J g _ (hp s (fun _ _ ↦ rfl))] at hd'
  simpa only [ht, hs, zeroField_pin_difference] using hd'

private lemma project_pair_bound (J : Interaction V) (hd : DSS J)
    (hc : MonotoneBoundaryCoupling J) (g : V → ℝ) (f : State B η → ℝ)
    {U : Finset V} {x : V} {s t : State B η} (hx : x ∈ U) (h : Adj x s t)
    (hs : s.val x = false) (ht : t.val x = true) :
    |(gibbs J g B η).project (observe U) f t - (gibbs J g B η).project (observe U) f s| ≤
      ∑ y, corr J x y * osc f y := by
  classical
  let C := B ∪ U
  have ord i (_ : i ∈ C) (hi : s.val i = true) : t.val i = true := by
    by_cases he : i = x
    · simpa [he] using ht
    · exact (h i he).symm.trans hi
  obtain ⟨π, h1, h2, hm⟩ := hc g C s.val t.val ord
  let F (u : Config V) := if he : Agrees B u η then f ⟨u, he⟩ else 0
  have hF (u : State B η) : F u.val = f u := dif_pos u.property
  have hpr (v : State B η) :
      (gibbs J g B η).project (observe U) f v = pinnedMean J g C v.val F := by
    rw [← project_gibbs J g U v F]
    have he : (fun u : State B η ↦ F u.val) = f := funext hF
    rw [he]
  let lift (v : State B η) (z : State C v.val) : State B η :=
    ⟨z.val, fun i hi ↦ (z.property i (mem_union_left _ hi)).trans (v.property i hi)⟩
  have hl (v : State B η) (z : State C v.val) : F z.val = f (lift v z) := hF (lift v z)
  rw [hpr s, hpr t, pinnedMean, pinnedMean]
  simp only [hl, ← h1, ← h2, ← π.mean_sub]
  apply (π.abs_mean_le _).trans
  have hb (u : State C s.val × State C t.val) :
      |f (lift t u.2) - f (lift s u.1)| ≤
        ∑ y, if u.1.val y ≠ u.2.val y then osc f y else 0 := by
    rw [abs_sub_comm]
    exact hamming_bound f (lift s u.1) (lift t u.2)
  apply (π.mean_mono hb).trans
  unfold Law.mean
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have hm' := mismatch_mean (g := g) (J := J) π h1 h2 hm y
  have hprob : π.mean (fun u ↦ if u.1.val y ≠ u.2.val y then (1 : ℝ) else 0) ≤
      corr J x y := by
    have hd' := dss_adj J hd g hx h hs ht y
    linarith only [hm', hd']
  calc
    _ = π.mean (fun u ↦ if u.1.val y ≠ u.2.val y then (1 : ℝ) else 0) * osc f y := by
      unfold Law.mean
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      by_cases he : u.1.val y ≠ u.2.val y <;> simp [he] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprob (osc_nonneg f _)

/-- One observed adjacent change gives the weighted Hamming estimate, and an
unobserved change gives identical conditional means. -/
theorem project_osc_pair (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (U : Finset V) (f : State B η → ℝ)
    {x : V} {s t : State B η} (h : Adj x s t) :
    |(gibbs J g B η).project (observe U) f s - (gibbs J g B η).project (observe U) f t| ≤
      if x ∈ U then ∑ y, corr J x y * osc f y else 0 := by
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx]
    cases hs : s.val x <;> cases ht : t.val x
    · have he : s = t := Subtype.ext (funext fun i ↦ by by_cases hi : i = x <;> simp_all [Adj])
      rw [he, sub_self, abs_zero]
      exact sum_nonneg fun y _ ↦ mul_nonneg (corr_nonneg J hc _ _) (osc_nonneg f _)
    · rw [abs_sub_comm]
      exact project_pair_bound J hd hc g f hx h hs ht
    · exact project_pair_bound J hd hc g f hx (fun i hi ↦ (h i hi).symm) ht hs
    · have he : s = t := Subtype.ext (funext fun i ↦ by by_cases hi : i = x <;> simp_all [Adj])
      rw [he, sub_self, abs_zero]
      exact sum_nonneg fun y _ ↦ mul_nonneg (corr_nonneg J hc _ _) (osc_nonneg f _)
  · have he := (observe_eq_iff U s t).mpr fun i hi ↦ h i (fun e ↦ hx (e ▸ hi))
    rw [ite_eq_right hx, Law.project_eq_of_eq _ _ _ he, sub_self, abs_zero]

end Ising
