import Ising.Magnetization
import Mathlib.Data.Finset.Powerset

namespace Ising

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma filter_size (k : ℕ) : (univ : Finset (Finset V)).filter (fun U ↦ U.card = k) =
    (univ : Finset V).powersetCard k := by
  rw [powersetCard_eq_filter, powerset_univ]

noncomputable def uniformSizeMask (k : ℕ) (hk : k ≤ Fintype.card V) : Law (Finset V) :=
  Law.normalize (fun U ↦ if U.card = k then 1 else 0) (fun U ↦ by split <;> norm_num)
    (by
      classical
      have he : ((univ : Finset V).powersetCard k).Nonempty :=
        powersetCard_nonempty.mpr (by simpa only [card_univ] using hk)
      rw [← sum_filter, filter_size, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast he.card_pos)

lemma uniformSizeMask_mass (k : ℕ) (hk : k ≤ Fintype.card V) (U : Finset V) :
    (uniformSizeMask k hk).mass U =
      if U.card = k then 1 / (((univ : Finset V).powersetCard k).card : ℝ) else 0 := by
  classical
  unfold uniformSizeMask Law.normalize
  change (if U.card = k then 1 else 0) / (∑ W : Finset V, if W.card = k then (1 : ℝ) else 0) = _
  rw [← sum_filter, filter_size]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  split <;> simp_all

lemma uniformSizeMask_mean (k : ℕ) (hk : k ≤ Fintype.card V) (F : Finset V → ℝ) :
    (uniformSizeMask k hk).mean F =
      (∑ U ∈ (univ : Finset V).powersetCard k, F U) / ((univ : Finset V).powersetCard k).card := by
  classical
  simp only [Law.mean, uniformSizeMask_mass, ite_mul, zero_mul, ← sum_filter,
    filter_size, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro U _
  ring

def picked (U : Finset V) (i : V) : ℝ := if i ∈ U then 1 else 0

lemma sum_picked (U : Finset V) : ∑ i, picked U i = U.card := by
  simp [picked]

private lemma uniformSize_count (k : ℕ) (hk : k ≤ Fintype.card V) (L : Finset V) :
    (uniformSizeMask k hk).mean (fun U ↦ if L ⊆ U then 1 else 0) =
      (Nat.choose (Fintype.card V - L.card) (k - L.card) : ℝ) /
        ((univ : Finset V).powersetCard k).card ∨ k < L.card := by
  classical
  by_cases h : L.card ≤ k
  · left
    rw [uniformSizeMask_mean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      card_filter_powersetCard_subset _ _ _ (subset_univ L) h, card_univ]
  · exact Or.inr (lt_of_not_ge h)

private lemma mean_of_eq_size (k : ℕ) (hk : k ≤ Fintype.card V)
    {F G : Finset V → ℝ} (h : ∀ U, U.card = k → F U = G U) :
    (uniformSizeMask k hk).mean F = (uniformSizeMask k hk).mean G := by
  rw [uniformSizeMask_mean, uniformSizeMask_mean]
  congr 1
  exact sum_congr rfl (fun U hU ↦ h U (mem_powersetCard.mp hU).2)

theorem uniformSize_one (k : ℕ) (hk : k ≤ Fintype.card V) (i : V) :
    (uniformSizeMask k hk).mean (fun U ↦ picked U i) = (k : ℝ) / Fintype.card V := by
  classical
  let μ : Law (Finset V) := uniformSizeMask k hk
  have hconst (j : V) : μ.mean (fun U ↦ picked U j) = μ.mean (fun U ↦ picked U i) := by
    by_cases h : 1 ≤ k
    · have (x : V) : μ.mean (fun U ↦ picked U x) =
          (Nat.choose (Fintype.card V - 1) (k - 1) : ℝ) /
            ((univ : Finset V).powersetCard k).card := by
        rcases uniformSize_count k hk ({x} : Finset V) with he | he
        · simpa [μ, picked] using he
        · simp only [card_singleton] at he
          omega
      rw [this j, this i]
    · have hz : k = 0 := by omega
      have (x : V) : μ.mean (fun U ↦ picked U x) = 0 := by
        calc
          _ = μ.mean (fun _ ↦ 0) := mean_of_eq_size k hk fun U hu ↦ by
            simp [picked, card_eq_zero.mp (hu.trans hz)]
          _ = _ := μ.mean_const 0
      rw [this j, this i]
  have hsum : μ.mean (fun U ↦ ∑ x, picked U x) = k :=
    (mean_of_eq_size k hk (G := fun _ ↦ (k : ℝ)) (fun U hu ↦ by rw [sum_picked, hu])).trans
      (μ.mean_const _)
  rw [μ.mean_sum] at hsum
  simp only [hconst, sum_const, card_univ, nsmul_eq_mul] at hsum
  have : Nonempty V := ⟨i⟩
  have hcard : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (eq_div_iff hcard.ne').mpr (by simpa [mul_comm] using hsum)

theorem uniformSize_two (k : ℕ) (hk : k ≤ Fintype.card V) {i j : V} (hij : i ≠ j) :
    (uniformSizeMask k hk).mean (fun U ↦ picked U i * picked U j) =
      (k : ℝ) / Fintype.card V * (((k : ℝ) - 1) / ((Fintype.card V : ℝ) - 1)) := by
  classical
  let μ : Law (Finset V) := uniformSizeMask k hk
  have hconst (x : V) (hx : i ≠ x) :
      μ.mean (fun U ↦ picked U i * picked U x) = μ.mean (fun U ↦ picked U i * picked U j) := by
    have hpair (y : V) : (fun U : Finset V ↦ picked U i * picked U y) =
        (fun U ↦ if ({i,y} : Finset V) ⊆ U then 1 else 0) := by
      funext U
      by_cases h₁ : i ∈ U <;> by_cases h₂ : y ∈ U <;> simp [picked, insert_subset_iff, h₁, h₂]
    by_cases h : 2 ≤ k
    · have (y : V) (hy : i ≠ y) : μ.mean (fun U ↦ picked U i * picked U y) =
          (Nat.choose (Fintype.card V - 2) (k - 2) : ℝ) /
            ((univ : Finset V).powersetCard k).card := by
        rw [hpair y]
        simpa [μ, hy, h.not_gt] using uniformSize_count k hk ({i,y} : Finset V)
      rw [this x hx, this j hij]
    · have (y : V) (hy : i ≠ y) : μ.mean (fun U ↦ picked U i * picked U y) = 0 := by
        rw [hpair y]
        calc
          _ = μ.mean (fun _ ↦ 0) := mean_of_eq_size k hk fun U hu ↦ by
            have he : ¬ ({i,y} : Finset V) ⊆ U := fun hh ↦ by
              have := card_le_card hh
              simp [hy, hu] at this
              omega
            simp [he]
          _ = _ := μ.mean_const _
      rw [this x hx, this j hij]
  have hsum : (∑ x, μ.mean (fun U ↦ picked U i * picked U x)) =
      (k : ℝ) * μ.mean (fun U ↦ picked U i) := by
    rw [← μ.mean_sum, ← μ.mean_smul]
    apply mean_of_eq_size k hk
    intro U hu
    rw [← mul_sum, sum_picked, hu, mul_comm]
  rw [← sum_erase_add _ _ (mem_univ i)] at hsum
  have hdiag : (fun U : Finset V ↦ picked U i * picked U i) = fun U ↦ picked U i := by
    funext U
    by_cases h : i ∈ U <;> simp [picked, h]
  have hs : (∑ x ∈ (univ : Finset V).erase i, μ.mean (fun U ↦ picked U i * picked U x)) =
      (((Fintype.card V - 1 : ℕ) : ℝ)) * μ.mean (fun U ↦ picked U i * picked U j) := by
    calc
      _ = ∑ _x ∈ (univ : Finset V).erase i, μ.mean (fun U ↦ picked U i * picked U j) :=
        sum_congr rfl fun x hx ↦ hconst x (Ne.symm (mem_erase.mp hx).1)
      _ = _ := by simp [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i)]
  have hc : 2 ≤ Fintype.card V := by
    have := card_le_univ ({i,j} : Finset V)
    simpa [hij] using this
  have hc' : 1 < (Fintype.card V : ℝ) := by exact_mod_cast (show 1 < Fintype.card V by omega)
  rw [hs, hdiag, uniformSize_one k hk i, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hsum
  rw [← mul_div_assoc, eq_div_iff (sub_pos.mpr hc').ne']
  nlinarith only [hsum]

end Ising
