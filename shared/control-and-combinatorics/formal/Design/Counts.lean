import Design.Template
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Journal.Forests

open scoped Classical
open Finset

noncomputable section

/-- The three possible special stars contribute between one and three copies of a label. -/
def hits {k : ℕ} (i : Fin 3) (j : Fin k) : ℕ :=
  ∑ a : Fin 3, if special a (i,j) then 1 else 0

theorem hits_le (i : Fin 3) (j : Fin k) : hits i j ≤ 3 := by
  unfold hits
  exact (sum_le_sum (g := fun _ => 1) (fun _ _ => by split <;> omega)).trans (by simp)

theorem hits_sum (hk : 2 ≤ k) (i : Fin 3) : ∑ j : Fin k, hits i j = k + 2 := by
  unfold hits
  rw [Finset.sum_comm]
  have h (a : Fin 3) : (∑ j : Fin k, if special a (i,j) then 1 else 0 : ℕ) =
      if a = i then k else 1 := by
    by_cases ha : i = a
    · subst a
      simp [special]
    have hn : a ≠ i := Ne.symm ha
    by_cases hb : i = mate a
    · let u : Fin k := ⟨1, by omega⟩
      have eq (j : Fin k) : special a (i,j) ↔ j = u := by
        rw [Fin.ext_iff]
        have hma : mate a ≠ a := by grind
        simp [special, hb, hma, u]
      simp_rw [eq]
      simp [hn]
    · let u : Fin k := ⟨0, by omega⟩
      have eq (j : Fin k) : special a (i,j) ↔ j = u := by
        rw [Fin.ext_iff]
        simp [special, ha, hb, u]
      simp_rw [eq]
      simp [hn]
  simp_rw [h]
  fin_cases i <;> simp [Fin.sum_univ_succ] <;> omega

def demand (t : ℕ) {k : ℕ} (i : Fin 3) (j : Fin k) : ℕ :=
  2 * (3 * t + k - 1 - k * hits i j)

theorem time_le (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) : 2 * k ≤ t := by
  have hh : 3*k*(k-1) < 2*t := by omega
  have he : k-1+1=k := by omega
  by_cases h : k=2
  · subst k; omega
  · have hn : 2 ≤ k-1 := by omega
    nlinarith

theorem demand_eq (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) (i : Fin 3) (j : Fin k) :
    demand t i j + 2 * k * hits i j = 2 * (3 * t + k - 1) := by
  have hj := Nat.mul_le_mul_left k (hits_le i j)
  have := time_le hk ht
  unfold demand
  rw [mul_assoc]
  omega

theorem demand_sum (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) (i : Fin 3) :
    ∑ j : Fin k, demand t i j = (t-1) * (3 * (2*k)) := by
  have h := sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun j _ => demand_eq hk ht i j)
  rw [sum_add_distrib, ← mul_sum, hits_sum hk, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := time_le hk ht
  have ht' : t - 1 + 1 = t := by omega
  have hh : 3*t + k - 1 + 1 = 3*t + k := by omega
  nlinarith [congrArg (fun a => a * k) ht', congrArg (fun a => a * k) hh]

theorem zero_hits (hk : 2 ≤ k) :
    hits 0 (⟨0, by omega⟩ : Fin k) = 2 ∧ hits 1 (⟨0, by omega⟩ : Fin k) = 1 ∧
    hits 2 (⟨0, by omega⟩ : Fin k) = 3 := by
  simp only [hits, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp [special, mate]

theorem demand_bounds (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    let z : Fin k := ⟨0, by omega⟩
    let a := demand t 0 z
    let b := demand t 1 z
    let c := demand t 2 z
    a+b ≥ c ∧ a+c ≥ b ∧ b+c ≥ a ∧ a+b+c ≤ 2*((t-1)*(3*(2*k))) ∧ Even (a+b+c) := by
  obtain ⟨ha,hb,hc⟩ := zero_hits hk
  have := time_le hk ht
  have hl := Nat.mul_le_mul_left (t-1) (show 3* (2*2) ≤ 3*(2*k) by omega)
  dsimp only [demand]
  rw [ha,hb,hc]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [Nat.even_iff]
  omega

end
end Journal.Forests

