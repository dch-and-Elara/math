import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ising

open Finset
open scoped BigOperators

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1

namespace Law

variable {Ω : Type*} [Fintype Ω]

noncomputable def mean (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ s, μ.mass s * f s

lemma mean_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ s, f s ≤ g s) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)

lemma mean_const (μ : Law Ω) (c : ℝ) : μ.mean (fun _ ↦ c) = c := by
  rw [mean, ← sum_mul, μ.total, one_mul]

lemma mean_sub (μ : Law Ω) (f g : Ω → ℝ) :
    μ.mean (fun s ↦ f s - g s) = μ.mean f - μ.mean g := by
  simp [mean, mul_sub, sum_sub_distrib]

lemma mean_smul (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.mean (fun s ↦ c * f s) = c * μ.mean f := by
  simp [mean, mul_left_comm _ c, mul_sum]

lemma abs_mean_le (μ : Law Ω) (f : Ω → ℝ) :
    |μ.mean f| ≤ μ.mean (fun s ↦ |f s|) := by
  simpa [mean, abs_mul, abs_of_nonneg (μ.nonneg _)] using
    (abs_sum_le_sum_abs (fun s ↦ μ.mass s * f s) univ)

/-- Normalization of an unnormalized mass. -/
noncomputable def normalize (w : Ω → ℝ) (hn : ∀ s, 0 ≤ w s)
    (hp : 0 < ∑ s, w s) : Law Ω where
  mass s := w s / ∑ t, w t
  nonneg s := div_nonneg (hn s) hp.le
  total := by simp_rw [div_eq_mul_inv]; rw [← sum_mul, ← div_eq_mul_inv, div_self hp.ne']

section Projection

variable {A : Type*} [DecidableEq A]

noncomputable def fiberMass (μ : Law Ω) (r : Ω → A) (a : A) : ℝ :=
  ∑ t, if r t = a then μ.mass t else 0

lemma fiberMass_pos (μ : Law Ω) (r : Ω → A) {s : Ω} (hs : 0 < μ.mass s) :
    0 < μ.fiberMass r (r s) := by
  classical
  apply hs.trans_le
  simpa [fiberMass] using
    (single_le_sum (f := fun t ↦ if r t = r s then μ.mass t else 0)
      (fun t _ ↦ by split <;> simp [μ.nonneg]) (mem_univ s))

noncomputable def given (μ : Law Ω) (r : Ω → A) (s : Ω)
    (hs : 0 < μ.mass s) : Law Ω :=
  normalize (fun t ↦ if r t = r s then μ.mass t else 0)
    (fun t ↦ by split <;> simp [μ.nonneg]) (μ.fiberMass_pos r hs)

/-- The conditional mean on a fiber of the observation map. -/
noncomputable def project (μ : Law Ω) (r : Ω → A) (f : Ω → ℝ) (s : Ω) : ℝ :=
  (∑ t, if r t = r s then μ.mass t * f t else 0) / μ.fiberMass r (r s)

lemma project_eq_given (μ : Law Ω) (r : Ω → A) (f : Ω → ℝ) (s : Ω)
    (hs : 0 < μ.mass s) : μ.project r f s = (μ.given r s hs).mean f := by
  unfold project mean given normalize fiberMass
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases h : r t = r s <;> simp only [h, ite_true, ite_false] <;> ring

lemma project_eq_of_eq (μ : Law Ω) (r : Ω → A) (f : Ω → ℝ) {s t : Ω}
    (h : r s = r t) : μ.project r f s = μ.project r f t := by
  simp only [project, h]

lemma project_reproduces (μ : Law Ω) (r : Ω → A) (hm : ∀ s, 0 < μ.mass s)
    (f : Ω → ℝ) (hf : ∀ s t, r s = r t → f s = f t) :
    μ.project r f = f := by
  funext s
  rw [μ.project_eq_given r f s (hm s), ← (μ.given r s (hm s)).mean_const (f s)]
  apply sum_congr rfl
  intro t _
  by_cases h : r t = r s
  · rw [hf t s h]
  · simp [given, normalize, h]

lemma detailed_balance (μ : Law Ω) (r : Ω → A) (hm : ∀ s, 0 < μ.mass s) (s t : Ω) :
    μ.mass s * (μ.given r s (hm s)).mass t =
      μ.mass t * (μ.given r t (hm t)).mass s := by
  by_cases h : r s = r t
  · simp only [given, normalize, ite_eq_left h, ite_eq_left h.symm]
    rw [h]
    ring
  · simp [given, normalize, h, Ne.symm h]

lemma project_symm (μ : Law Ω) (r : Ω → A) (hm : ∀ s, 0 < μ.mass s)
    (f g : Ω → ℝ) :
    μ.mean (fun s ↦ f s * μ.project r g s) =
      μ.mean (fun s ↦ g s * μ.project r f s) := by
  simp_rw [mean, project_eq_given μ r _ _ (hm _), mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  calc
    μ.mass s * (f s * ((μ.given r s (hm s)).mass t * g t)) =
        (μ.mass s * (μ.given r s (hm s)).mass t) * (g t * f s) := by ring
    _ = μ.mass t * (g t * ((μ.given r t (hm t)).mass s * f s)) := by
      rw [detailed_balance]
      ring

lemma project_energy (μ : Law Ω) (r : Ω → A) (hm : ∀ s, 0 < μ.mass s) (f : Ω → ℝ) :
    μ.mean (fun s ↦ f s * μ.project r f s) =
      μ.mean (fun s ↦ (μ.project r f s)^2) := by
  calc
    μ.mean (fun s ↦ f s * μ.project r f s) =
        μ.mean (fun s ↦ f s * μ.project r (μ.project r f) s) := by
      rw [μ.project_reproduces r hm _ (fun _ _ ↦ μ.project_eq_of_eq r f)]
    _ = _ := by rw [μ.project_symm r hm]; simp only [pow_two]

end Projection
end Law
end Ising
