import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Rate
open Filter
open scoped Topology

theorem near {A : Type*} {τ : ℝ} (hτ : 0 < τ) (n : A → ℕ) (size : A → ℝ)
    (hub : ∀ a, size a ≤ τ ^ (n a))
    (h : ¬ ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧ ∀ a, size a ≤ C * R ^ (n a)) (k : ℕ) :
    ∃ a, 0 < size a ∧ k < n a ∧
      ((n a : ℝ) * Real.log τ - Real.log (size a)) / (n a : ℝ) ≤ ((k : ℝ)+1)⁻¹ := by
  let t := (k : ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  let R := τ / Real.exp t⁻¹
  have hR : 0 < R := div_pos hτ (Real.exp_pos _)
  have hs : R < τ := div_lt_self hτ (Real.one_lt_exp_iff.mpr (inv_pos.mpr ht))
  have ex : ∃ a, Real.exp 1 * R ^ (n a) < size a := by
    by_contra! hc
    exact h ⟨_,_,Real.exp_pos 1,hR,hs,hc⟩
  obtain ⟨a,ha⟩ := ex
  have hp : 0 < size a := (mul_pos (Real.exp_pos _) (pow_pos hR _)).trans ha
  have hlo := Real.log_lt_log (by positivity) ha
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hR _).ne',Real.log_exp,Real.log_pow] at hlo
  have hu := Real.log_le_log hp (hub a)
  rw [Real.log_pow] at hu
  unfold R at hlo
  rw [Real.log_div hτ.ne' (Real.exp_pos _).ne',Real.log_exp] at hlo
  have hnt : t < (n a : ℝ) := by
    have h' : 1 < (n a : ℝ) * t⁻¹ := by linarith
    rwa [← div_eq_mul_inv,one_lt_div ht] at h'
  have hkn : k + 1 < n a := by unfold t at hnt; exact_mod_cast hnt
  refine ⟨a,hp,by omega,?_⟩
  rw [div_le_iff₀ (ht.trans hnt)]
  change _ ≤ t⁻¹ * _
  linarith

theorem exp_gap {A : Type*} {τ : ℝ} (hτ : 0 < τ) (n : A → ℕ) (size : A → ℝ)
    (hub : ∀ a, size a ≤ τ ^ (n a))
    (no : ∀ u : ℕ → A, (∀ k, 0 < size (u k)) → (∀ k, 0 < n (u k)) →
      Tendsto (n ∘ u) atTop atTop →
      Tendsto (fun k => ((n (u k) : ℝ) * Real.log τ - Real.log (size (u k))) / (n (u k) : ℝ))
        atTop (𝓝 0) → False) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧ ∀ a, size a ≤ C * R ^ (n a) := by
  by_contra h
  choose a hpos hn hbound using near hτ n size hub h
  apply no a hpos (fun k => (Nat.zero_le k).trans_lt (hn k))
    (tendsto_atTop_mono (fun k => (hn k).le) tendsto_id)
  apply squeeze_zero _ hbound
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · intro k
    have hu := Real.log_le_log (hpos k) (hub (a k))
    rw [Real.log_pow] at hu
    exact div_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg _)

#print axioms exp_gap
end Rate
