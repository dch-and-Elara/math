import Ising.Sequence
import Ising.Semantics

namespace Ising

open Finset
open scoped BigOperators

namespace Law

variable {Ω X A A' : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

/-- Exact finite pushforward. Zero mass on empty fibers is allowed. -/
noncomputable def push (μ : Law Ω) (r : Ω → X) : Law X where
  mass := μ.fiberMass r
  nonneg x := sum_nonneg fun i _ ↦ by by_cases h : r i = x <;> simp [h, μ.nonneg]
  total := by
    unfold fiberMass
    rw [sum_comm]
    simp [μ.total]

@[simp] theorem push_mean (μ : Law Ω) (r : Ω → X) (f : X → ℝ) :
    (μ.push r).mean f = μ.mean (fun s ↦ f (r s)) := by
  simp only [mean, push, fiberMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem push_comp {Y : Type*} [Fintype Y] [DecidableEq Y]
    (μ : Law Ω) (r : Ω → X) (s : X → Y) : (μ.push r).push s = μ.push (s ∘ r) := by
  have h (y : Y) : ((μ.push r).push s).mass y = (μ.push (s ∘ r)).mass y := by
    change (μ.push r).fiberMass s y = μ.fiberMass (s ∘ r) y
    have hf (ν : Law X) (g : X → Y) :
        ν.fiberMass g y = ν.mean (fun x ↦ if g x = y then 1 else 0) := by
      simp [fiberMass, mean, mul_ite]
    rw [hf, push_mean]
    simp [fiberMass, mean, mul_ite]
  cases hl : (μ.push r).push s with
  | mk m hn ht =>
    cases hr : μ.push (s ∘ r) with
    | mk m' hn' ht' =>
      have hm : m = m' := funext fun y ↦ by simpa only [hl, hr] using h y
      subst m'
      rfl

variable [DecidableEq A] [DecidableEq A']

theorem project_obs_congr (μ : Law Ω) (r : Ω → A) (q : Ω → A')
    (h : ∀ s t, r s = r t ↔ q s = q t) (f : Ω → ℝ) :
    μ.project r f = μ.project q f := by
  funext s
  simp only [project, fiberMass, h]

lemma project_eq_mean_div (μ : Law Ω) (obs : Ω → A) (f : Ω → ℝ) (s : Ω) :
    μ.project obs f s = μ.mean (fun t ↦ if obs t = obs s then f t else 0) /
      μ.mean (fun t ↦ if obs t = obs s then 1 else 0) := by
  simp [project, fiberMass, mean, mul_ite]

theorem project_push (μ : Law Ω) (r : Ω → X) (obs : X → A) (f : X → ℝ) (s : Ω) :
    (μ.push r).project obs f (r s) = μ.project (obs ∘ r) (f ∘ r) s := by
  rw [project_eq_mean_div, project_eq_mean_div, push_mean, push_mean]
  rfl

end Law

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def restrictSpin (e : W ↪ V) (s : ZeroState V) : ZeroState W :=
  ⟨fun x ↦ s.val (e x), fun _ h ↦ False.elim (notMem_empty _ h)⟩

noncomputable def spinMarginal (μ : Law (ZeroState V)) (e : W ↪ V) : Law (ZeroState W) :=
  μ.push (restrictSpin e)

theorem observe_restrict_iff (e : W ↪ V) (U : Finset W) (s t : ZeroState V) :
    observe U (restrictSpin e s) = observe U (restrictSpin e t) ↔
      observe (U.map e) s = observe (U.map e) t := by
  rw [observe_eq_iff, observe_eq_iff]
  constructor
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact h y hy
  · intro h x hx
    exact h (e x) (mem_map_of_mem e hx)

theorem variance_marginal (μ : Law (ZeroState V)) (e : W ↪ V) (f : ZeroState W → ℝ) :
    variance (spinMarginal μ e) f = variance μ (f ∘ restrictSpin e) := by
  simp [variance, center, spinMarginal, Function.comp_def]

theorem clue_marginal (μ : Law (ZeroState V)) (e : W ↪ V)
    (f : ZeroState W → ℝ) (U : Finset W) :
    clue (spinMarginal μ e) f U = clue μ (f ∘ restrictSpin e) (U.map e) := by
  unfold clue
  rw [variance_marginal]
  congr 1
  unfold spinMarginal
  rw [Law.push_mean]
  apply congrArg μ.mean
  funext s
  rw [μ.project_push (restrictSpin e) (observe U)]
  rw [μ.project_obs_congr (observe U ∘ restrictSpin e) (observe (U.map e))
    (observe_restrict_iff e U)]
  simp [center, Law.push_mean, Function.comp_def]
  rfl

noncomputable def promoteMask (q : Law (Finset W)) (e : W ↪ V) : Law (Finset V) :=
  q.push fun U ↦ U.map e

theorem jointClue_marginal (μ : Law (ZeroState V)) (e : W ↪ V)
    (f : ZeroState W → ℝ) (q : Law (Finset W)) :
    jointClue (spinMarginal μ e) q f = jointClue μ (promoteMask q e) (f ∘ restrictSpin e) := by
  unfold jointClue promoteMask
  rw [Law.push_mean]
  apply congrArg q.mean
  funext U
  exact clue_marginal μ e f U

theorem reveal_promoteMask (q : Law (Finset W)) (e : W ↪ V) (x : W) :
    reveal (promoteMask q e) (e x) = reveal q x := by
  unfold reveal promoteMask
  rw [Law.push_mean]
  simp

theorem reveal_promoteMask_outside (q : Law (Finset W)) (e : W ↪ V) {x : V}
    (hx : x ∉ Set.range e) : reveal (promoteMask q e) x = 0 := by
  have he (U : Finset W) : x ∉ U.map e := fun h ↦ by
    obtain ⟨y, _, he⟩ := mem_map.mp h
    exact hx ⟨y, he⟩
  simp [reveal, promoteMask, he, q.mean_const]

theorem reveal_promoteMask_le (q : Law (Finset W)) (e : W ↪ V)
    {δ : ℝ} (hn : 0 ≤ δ) (h : ∀ x, reveal q x ≤ δ) (x : V) :
    reveal (promoteMask q e) x ≤ δ := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y,rfl⟩ := hx
    rw [reveal_promoteMask]
    exact h y
  · rw [reveal_promoteMask_outside q e hx]
    exact hn

end Ising
