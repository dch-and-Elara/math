import Ising.Cube
import Ising.Spectral

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1300000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

noncomputable def reveal (q : Law (Finset V)) (x : V) : ℝ :=
  q.mean (fun U ↦ if x ∈ U then 1 else 0)

lemma reveal_nonneg (q : Law (Finset V)) (x : V) : 0 ≤ reveal q x := by
  apply sum_nonneg
  intro U _
  apply mul_nonneg (q.nonneg U)
  by_cases h : x ∈ U <;> simp [h]

noncomputable def average (μ : Law (State B η)) (q : Law (Finset V))
    (f : State B η → ℝ) (s : State B η) : ℝ :=
  q.mean (fun U ↦ μ.project (observe U) f s)

lemma average_const (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (q : Law (Finset V)) (c : ℝ) (s : State B η) : average μ q (fun _ ↦ c) s = c := by
  unfold average
  simp_rw [μ.project_reproduces _ hm (fun _ ↦ c) (fun _ _ _ ↦ rfl)]
  exact q.mean_const c

noncomputable def center (μ : Law (State B η)) (f : State B η → ℝ) (s : State B η) : ℝ :=
  f s - μ.mean f

lemma center_mean (μ : Law (State B η)) (f : State B η → ℝ) : μ.mean (center μ f) = 0 := by
  unfold center
  rw [μ.mean_sub, μ.mean_const, sub_self]

noncomputable def variance (μ : Law (State B η)) (f : State B η → ℝ) : ℝ :=
  μ.mean (fun s ↦ (center μ f s)^2)

noncomputable def clue (μ : Law (State B η)) (f : State B η → ℝ) (U : Finset V) : ℝ :=
  μ.mean (fun s ↦ (μ.project (observe U) (center μ f) s)^2) / variance μ f

noncomputable def jointClue (μ : Law (State B η)) (q : Law (Finset V))
    (f : State B η → ℝ) : ℝ := q.mean (clue μ f)

lemma variance_nonneg (μ : Law (State B η)) (f : State B η → ℝ) : 0 ≤ variance μ f :=
  sum_nonneg fun s _ ↦ mul_nonneg (μ.nonneg s) (sq_nonneg _)

lemma jointClue_eq (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (q : Law (Finset V)) (f : State B η → ℝ) :
    jointClue μ q f =
      μ.mean (fun s ↦ center μ f s * average μ q (center μ f) s) / variance μ f := by
  unfold jointClue clue average
  simp_rw [← μ.project_energy _ hm, Law.mean, div_eq_mul_inv, ← mul_assoc,
    ← sum_mul]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro U _
  ring

lemma project_contracts_sq (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (f : State B η → ℝ) (U : Finset V) :
    μ.mean (fun s ↦ (μ.project (observe U) f s)^2) ≤ μ.mean (fun s ↦ (f s)^2) := by
  have hzero : 0 ≤ μ.mean (fun s ↦ (f s - μ.project (observe U) f s)^2) :=
    sum_nonneg fun s _ ↦ mul_nonneg (μ.nonneg s) (sq_nonneg _)
  have hident : μ.mean (fun s ↦ (f s - μ.project (observe U) f s)^2) =
      μ.mean (fun s ↦ (f s)^2) - 2 * μ.mean (fun s ↦ f s * μ.project (observe U) f s) +
        μ.mean (fun s ↦ (μ.project (observe U) f s)^2) := by
    unfold Law.mean
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    ring
  rw [hident, μ.project_energy _ hm] at hzero
  linarith

lemma jointClue_le_one (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (q : Law (Finset V)) (f : State B η → ℝ) : jointClue μ q f ≤ 1 := by
  rw [jointClue, ← q.mean_const 1]
  apply q.mean_mono
  intro U
  have hv := variance_nonneg μ f
  rcases hv.eq_or_lt with hz | hp
  · simp [clue, ← hz]
  · exact (div_le_iff₀ hp).mpr (by simpa [variance] using project_contracts_sq μ hm (center μ f) U)

noncomputable def centeredMatrix (μ : Law (State B η)) (q : Law (Finset V)) :
    Matrix (State B η) (State B η) ℝ :=
  fun s t ↦ (Real.sqrt (μ.mass s) * Real.sqrt (μ.mass t)) *
    (q.mean (fun U ↦ if observe U t = observe U s then
      (μ.fiberMass (observe U) (observe U s))⁻¹ else 0) - 1)

lemma centeredMatrix_symm (μ : Law (State B η)) (q : Law (Finset V)) :
    (centeredMatrix μ q).IsHermitian := by
  apply isHermitian_of_symm
  intro s t
  unfold centeredMatrix
  rw [mul_comm (Real.sqrt (μ.mass s))]
  congr 2
  apply congrArg q.mean
  funext U
  by_cases h : observe U t = observe U s
  · simp only [h, ite_true]
  · simp [h, Ne.symm h]

noncomputable def scale (μ : Law (State B η)) (f : State B η → ℝ) (s : State B η) : ℝ :=
  Real.sqrt (μ.mass s) * f s

lemma scale_surjective (μ : Law (State B η)) (hm : ∀ s, 0 < μ.mass s)
    (v : State B η → ℝ) : ∃ f, scale μ f = v := by
  refine ⟨fun s ↦ v s / Real.sqrt (μ.mass s), funext fun s ↦ ?_⟩
  unfold scale
  field_simp [(Real.sqrt_pos_of_pos (hm s)).ne']

lemma scale_mulVec (μ : Law (State B η)) (q : Law (Finset V))
    (f : State B η → ℝ) (s : State B η) :
    (centeredMatrix μ q).mulVec (scale μ f) s =
      Real.sqrt (μ.mass s) * (average μ q f s - μ.mean f) := by
  unfold centeredMatrix Matrix.mulVec dotProduct scale average Law.project
  let w (U : Finset V) (t : State B η) := if observe U t = observe U s then
    (μ.fiberMass (observe U) (observe U s))⁻¹ else 0
  change (∑ t, (Real.sqrt (μ.mass s) * Real.sqrt (μ.mass t)) *
    ((q.mean fun U ↦ w U t) - 1) * (Real.sqrt (μ.mass t) * f t)) =
      Real.sqrt (μ.mass s) * ((q.mean fun U ↦
        (∑ t, if observe U t = observe U s then μ.mass t * f t else 0) /
          μ.fiberMass (observe U) (observe U s)) - μ.mean f)
  have ha (t : State B η) :
      (Real.sqrt (μ.mass s) * Real.sqrt (μ.mass t)) *
          ((q.mean fun U ↦ w U t) - 1) * (Real.sqrt (μ.mass t) * f t) =
      Real.sqrt (μ.mass s) * (((q.mean fun U ↦ w U t) * (μ.mass t * f t)) - μ.mass t * f t) := by
    calc
      _ = Real.sqrt (μ.mass s) * (Real.sqrt (μ.mass t)^2 *
          (((q.mean fun U ↦ w U t) - 1) * f t)) := by ring
      _ = _ := by rw [Real.sq_sqrt (μ.nonneg t)]; ring
  simp_rw [ha, ← mul_sum, sum_sub_distrib]
  unfold Law.mean
  congr 2
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  simp only [mul_assoc (q.mass U)]
  rw [← mul_sum]
  congr 1
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases h : observe U t = observe U s <;> simp [w, h] <;> ring

lemma centeredMatrix_quad (μ : Law (State B η)) (q : Law (Finset V))
    (f : State B η → ℝ) :
    quad (centeredMatrix μ q) (scale μ f) = μ.mean (fun s ↦ f s * (average μ q f s - μ.mean f)) := by
  change (∑ s, scale μ f s * (centeredMatrix μ q).mulVec (scale μ f) s) = _
  rw [show (μ.mean fun s ↦ f s * (average μ q f s - μ.mean f)) =
    ∑ s, μ.mass s * (f s * (average μ q f s - μ.mean f)) from rfl]
  simp only [scale_mulVec, scale]
  apply sum_congr rfl
  intro s _
  calc
    _ = Real.sqrt (μ.mass s)^2 * (f s * (average μ q f s - μ.mean f)) := by ring
    _ = _ := by rw [Real.sq_sqrt (μ.nonneg s)]

lemma scale_sum_sq (μ : Law (State B η)) (f : State B η → ℝ) :
    ∑ s, (scale μ f s)^2 = μ.mean (fun s ↦ (f s)^2) := by
  simp only [scale, Law.mean, mul_pow, Real.sq_sqrt (μ.nonneg _)]

end Ising
