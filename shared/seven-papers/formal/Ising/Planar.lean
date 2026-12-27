import Ising.Translation
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ising

open Finset

abbrev Torus (n : ℕ) := ZMod n × ZMod n

def torusNeighbor {n : ℕ} (s t : Torus n) : Prop :=
  s ≠ t ∧
    ((s.1 = t.1 ∧ (s.2 = t.2 + 1 ∨ t.2 = s.2 + 1)) ∨
      (s.2 = t.2 ∧ (s.1 = t.1 + 1 ∨ t.1 = s.1 + 1)))

lemma torusNeighbor_symm {n : ℕ} (s t : Torus n) : torusNeighbor s t ↔ torusNeighbor t s := by
  simp only [torusNeighbor]
  constructor <;> intro h
  · exact ⟨Ne.symm h.1, h.2.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h ↦ Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  · exact ⟨Ne.symm h.1, h.2.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h ↦ Or.inr ⟨h.1.symm, h.2.symm⟩)⟩

lemma torusNeighbor_translate {n : ℕ} (a s t : Torus n) :
    torusNeighbor (a+s) (a+t) ↔ torusNeighbor s t := by
  simp [torusNeighbor, add_assoc]

noncomputable def torusInteraction (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Interaction (Torus n) where
  J s t := by classical exact if torusNeighbor s t then β else 0
  symm s t := by classical simp only [torusNeighbor_symm s t]
  nonneg s t := by classical split <;> simp_all
  diagonal s := by classical simp [torusNeighbor]

lemma torusInteraction_invariant (n : ℕ) [NeZero n] (β : ℝ) (hβ : 0 ≤ β) :
    TranslationInvariant (torusInteraction n β hβ) := by
  intro a s t
  simp only [torusInteraction]
  have h := torusNeighbor_translate a s t
  by_cases he : torusNeighbor s t
  · simp [he, h.mpr he]
  · have hn : ¬ torusNeighbor (a+s) (a+t) := (not_congr h).mpr he
    simp [he, hn]

noncomputable def criticalBeta : ℝ := Real.log (1 + Real.sqrt 2) / 2

lemma criticalBeta_nonneg : 0 ≤ criticalBeta :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by norm_num)

noncomputable def criticalTorus (n : ℕ) : Interaction (Torus n) :=
  torusInteraction n criticalBeta criticalBeta_nonneg

/-- The upper bound for each deterministic k-site sample. The torus
susceptibility estimate is taken from the original critical model literature. -/
theorem critical_torus_clue_upper (n : ℕ) [NeZero n]
    (hd : DSS (criticalTorus n)) (hc : MonotoneBoundaryCoupling (criticalTorus n))
    {C : ℝ} (hC : 0 ≤ C)
    (hχ : ∀ i : Torus n, rowSusceptibility (criticalTorus n) i ≤ C * (n : ℝ) ^ (7/4 : ℝ))
    (f : State (∅ : Finset (Torus n)) (fun _ ↦ false) → ℝ)
    (hf : ∀ a s, f (translateSpin a s) = f s) (U : Finset (Torus n)) :
    clue (zeroLaw (criticalTorus n)) f U ≤ min 1 (C * U.card / (n : ℝ) ^ (1/4 : ℝ)) := by
  let J := criticalTorus n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hN : (Fintype.card (Torus n) : ℝ) = (n : ℝ)^2 := by
    simp [Torus, Fintype.card_prod, ZMod.card, pow_two]
  have hp : (0 : ℝ) ≤ U.card / Fintype.card (Torus n) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh := translation_invariant_mask_clue J hd hc
    (torusInteraction_invariant n criticalBeta criticalBeta_nonneg) f hf U
  apply hh.trans
  have hnrm := corr_norm_le_rows J hc (mul_nonneg hC (Real.rpow_nonneg hn.le _)) hχ
  apply min_le_min_left
  apply (mul_le_mul_of_nonneg_left hnrm hp).trans
  rw [hN]
  have hpow : (n : ℝ)^2 = (n : ℝ) ^ (7/4 : ℝ) * (n : ℝ) ^ (1/4 : ℝ) := by
    rw [← Real.rpow_add hn, show (7/4 + 1/4 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  exact le_of_eq (by field_simp [Real.rpow_pos_of_pos hn])

end Ising
