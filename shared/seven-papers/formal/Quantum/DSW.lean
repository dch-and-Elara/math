import Quantum.Codes
import Quantum.Products
import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped Matrix

namespace Quantum

/-- DSW arXiv:1002.2514v2, Lemma 7, restricted to its ordinary coding bound.
This proposition is a named external hypothesis at its use sites. -/
def DSWLemma7 : Prop :=
  ∀ {I M R K : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype R] [DecidableEq R] [Fintype K] (S : Submodule ℂ (Sq I)),
    OperatorSystem S → OrdinaryCode S M R K → (Fintype.card M : ℝ) ≤ theta S

/-- DSW arXiv:1002.2514v2, Corollary 10, with the product written in
coordinates given by an equivalence with the product basis. -/
def DSWCorollary10 : Prop :=
  ∀ {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (e : L ≃ I × J)
    (S : Submodule ℂ (Sq I)) (T : Submodule ℂ (Sq J)),
    OperatorSystem S → OperatorSystem T → theta (productGraph e S T) = theta S * theta T

theorem theta_power_of_DSW (hmul : DSWCorollary10) {I : Type} [Fintype I] [DecidableEq I]
    (S : Submodule ℂ (Sq I)) (hs : OperatorSystem S) (n : ℕ) :
    theta (power (κ := Fin n) S) = theta S ^ n := by
  induction n with
  | zero => simp [theta_power_zero]
  | succ n ih =>
    rw [power_succ, hmul _ _ _ hs (operatorSystem_power hs), ih, pow_succ, mul_comm]

noncomputable def normalizedBits (N n : ℕ) : ℝ := Real.logb 2 N / n

theorem normalizedBits_mono_bound {N n : ℕ} (hn : 0 < n) (hN : 0 < N)
    {t : ℝ} (hb : (N : ℝ) ≤ t ^ n) :
    normalizedBits N n ≤ Real.logb 2 t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hN' hb
  rw [Real.logb_pow] at hl
  exact (div_le_iff₀ hn').mpr (by simpa [mul_comm] using hl)

theorem normalizedBits_pow {d n : ℕ} (hn : 0 < n) :
    normalizedBits (d ^ n) n = Real.logb 2 d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedBits, Real.logb_pow, hn']

end Quantum
