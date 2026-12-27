import Ising.Semantics
import Ising.Threshold
import Ising.Susceptibility

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1800000

variable {Ω A A' : Type*} [Fintype Ω] [DecidableEq A] [DecidableEq A']

theorem Law.project_tower (μ : Law Ω) (hm : ∀ s, 0 < μ.mass s)
    (r : Ω → A) (R : Ω → A') (hh : ∀ s t, R s = R t → r s = r t) (f : Ω → ℝ) :
    μ.project r (μ.project R f) = μ.project r f := by
  classical
  let D s := μ.project r (μ.project R f) s - μ.project r f s
  have ht (k : Ω → ℝ) : μ.project R (μ.project r k) = μ.project r k :=
    μ.project_reproduces R hm _ (fun s t h ↦ μ.project_eq_of_eq r k (hh s t h))
  have hpair (k : Ω → ℝ) :
      μ.mean (fun s ↦ k s * μ.project r (μ.project R f) s) =
        μ.mean (fun s ↦ k s * μ.project r f s) := by
    rw [μ.project_symm r hm k (μ.project R f)]
    simp only [mul_comm (μ.project R f _)]
    rw [μ.project_symm R hm (μ.project r k) f, ht, μ.project_symm r hm f k]
  have hzero : μ.mean (fun s ↦ (D s)^2) = 0 := by
    have he (s : Ω) : (D s)^2 =
        D s * μ.project r (μ.project R f) s - D s * μ.project r f s := by unfold D; ring
    simp only [he, μ.mean_sub, hpair, sub_self]
  funext s
  apply sub_eq_zero.mp
  change D s = 0
  by_contra h
  have hp := mul_pos (hm s) (sq_pos_of_ne_zero h)
  have hh' := single_le_sum (f := fun t ↦ μ.mass t * (D t)^2)
    (fun t _ ↦ mul_nonneg (μ.nonneg t) (sq_nonneg _)) (mem_univ s)
  change μ.mass s * (D s)^2 ≤ μ.mean (fun t ↦ (D t)^2) at hh'
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

noncomputable def totalSpin (s : State B η) : ℝ := ∑ i, spin (s.val i)

lemma totalSpin_center_osc (μ : Law (State B η)) (x : V) :
    osc (center μ totalSpin) x ≤ 2 := by
  apply osc_le _ _ (by norm_num)
  intro s t h
  simp only [center, sub_sub_sub_cancel_right, totalSpin, ← sum_sub_distrib]
  rw [sum_eq_single x]
  · cases hs : s.val x <;> cases ht : t.val x <;> norm_num [spin, hs, ht]
  · intro i _ hi
    simp [h i hi]
  · simp

private def forceSpin (x : V) (hx : x ∉ B) (s : State B η) (b : Bool) : State B η :=
  ⟨Function.update s.val x b, fun i hi ↦ by
    have hix : i ≠ x := fun he ↦ hx (he ▸ hi)
    simp [Function.update_of_ne hix, s.property i hi]⟩

private lemma same_obs_pin (T : Finset V) {x : V} (hx : x ∈ B) (s t : State B η) :
    observe (insert x T) s = observe (insert x T) t ↔ observe T s = observe T t := by
  simp only [observe_eq_iff]
  constructor
  · exact fun h i hi ↦ h i (mem_insert_of_mem hi)
  · intro h i hi
    rcases mem_insert.mp hi with hix | hi
    · rw [hix]
      exact (s.property x hx).trans (t.property x hx).symm
    · exact h i hi

private lemma project_insert_increment (J : Interaction V) (hd : DSS J)
    (hc : MonotoneBoundaryCoupling J) (g : V → ℝ)
    {χ : ℝ} (hχ : 0 ≤ χ) (hrow : ∀ i, rowSusceptibility J i ≤ χ)
    (T : Finset V) (x : V) (f : State B η → ℝ) (hf : ∀ i, osc f i ≤ 2) :
    let μ := gibbs J g B η
    μ.mean (fun s ↦ (μ.project (observe (insert x T)) f s)^2) -
      μ.mean (fun s ↦ (μ.project (observe T) f s)^2) ≤ χ^2 := by
  let μ := gibbs J g B η
  let U := insert x T
  let F := μ.project (observe U) f
  change μ.mean (fun s ↦ (F s)^2) - μ.mean (fun s ↦ (μ.project (observe T) f s)^2) ≤ _
  have hm := gibbs_pos J g B η
  by_cases hx : x ∈ B
  · have hp : F = μ.project (observe T) f := by
      funext s
      simp only [F, U, Law.project, Law.fiberMass, same_obs_pin T hx]
    rw [hp, sub_self]
    exact sq_nonneg _
  · let H (s : State B η) := (F (forceSpin x hx s true) + F (forceSpin x hx s false))/2
    have hmid (s t : State B η) (h : observe T s = observe T t) (b : Bool) :
        F (forceSpin x hx s b) = F (forceSpin x hx t b) := by
      apply μ.project_eq_of_eq (observe U) f
      apply (observe_eq_iff U _ _).mpr
      intro i hi
      by_cases he : i = x
      · subst i; simp [forceSpin]
      · have hi' : i ∈ T := (mem_insert.mp hi).resolve_left he
        simpa [forceSpin, Function.update_of_ne he] using (observe_eq_iff T s t).mp h i hi'
    have hH (s t : State B η) (h : observe T s = observe T t) : H s = H t := by
      unfold H
      rw [hmid s t h true, hmid s t h false]
    have hgap (s : State B η) : |F (forceSpin x hx s true) - F (forceSpin x hx s false)| ≤ 2*χ := by
      have ha : Adj x (forceSpin x hx s true) (forceSpin x hx s false) :=
        fun i hi ↦ by simp [forceSpin, Function.update_of_ne hi]
      have hh := project_osc_pair J hd hc g U f ha
      rw [ite_eq_left (mem_insert_self x T)] at hh
      apply hh.trans
      calc
        _ ≤ ∑ y, corr J x y * 2 :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (corr_nonneg J hc x i)
        _ ≤ _ := by
          rw [← sum_mul, mul_comm 2]
          exact mul_le_mul_of_nonneg_right (hrow x) (by norm_num)
    have hpoint (s : State B η) : (F s - H s)^2 ≤ χ^2 := by
      have he : forceSpin x hx s (s.val x) = s := Subtype.ext (by simp [forceSpin])
      have hh : |F s - H s| ≤ χ := by
        have ha := abs_le.mp (hgap s)
        unfold H
        calc
          _ = |F (forceSpin x hx s (s.val x)) -
            (F (forceSpin x hx s true) + F (forceSpin x hx s false))/2| := by rw [he]
          _ ≤ _ := by
            cases h : s.val x <;> rw [abs_le] <;> constructor <;> linarith only [ha.1, ha.2]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hχ).mpr hh
    have hInc := project_optimal μ hm T F H hH
    have hTower : μ.project (observe T) F = μ.project (observe T) f :=
      μ.project_tower hm _ _ (fun s t he ↦
        (observe_eq_iff T s t).mpr (fun i hi ↦ (observe_eq_iff U s t).mp he i (mem_insert_of_mem hi))) f
    rw [hTower] at hInc
    exact hInc.trans ((μ.mean_mono hpoint).trans_eq (μ.mean_const _))

theorem deterministic_magnetization_upper (J : Interaction V) (hd : DSS J)
    (hc : MonotoneBoundaryCoupling J) (g : V → ℝ)
    {χ : ℝ} (hχ : 0 ≤ χ) (hrow : ∀ i, rowSusceptibility J i ≤ χ)
    (U : Finset V) (hv : 0 < variance (gibbs J g B η) totalSpin) :
    clue (gibbs J g B η) totalSpin U ≤ (U.card : ℝ)*χ^2 / variance (gibbs J g B η) totalSpin := by
  let μ := gibbs J g B η
  let F := center μ totalSpin
  apply div_le_div_of_nonneg_right _ hv.le
  change μ.mean (fun s ↦ (μ.project (observe U) F s)^2) ≤ _
  induction U using Finset.induction_on with
  | empty =>
    have he (s : State B η) : μ.project (observe ∅) F s = 0 := by
      have hObs (t : State B η) : observe (∅ : Finset V) t = observe ∅ s :=
        (observe_eq_iff ∅ _ _).mpr (by simp [Agrees])
      simp only [Law.project, Law.fiberMass, hObs, ite_true, μ.total, div_one]
      exact center_mean μ totalSpin
    simp only [he, zero_pow (by norm_num : (2:ℕ) ≠ 0), μ.mean_const, card_empty,
      Nat.cast_zero, zero_mul, le_refl]
  | @insert x T hx ih =>
    have hh := project_insert_increment J hd hc g hχ hrow T x F (totalSpin_center_osc μ)
    rw [card_insert_of_notMem hx, Nat.cast_succ]
    linarith only [hh, ih]

end Ising
