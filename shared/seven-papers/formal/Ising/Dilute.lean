import Ising.Translation
import Ising.Magnetization

namespace Ising

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]

lemma translate_corr (J : Interaction V) (hJ : TranslationInvariant J) (a i j : V) :
    corr J (a+i) (a+j) = corr J i j := by
  change (zeroLaw J).mean (fun s ↦ spin (s.val (a+i)) * spin (s.val (a+j))) =
    (zeroLaw J).mean (fun s ↦ spin (s.val i) * spin (s.val j))
  rw [translate_mean J hJ a (fun s ↦ spin (s.val (a+i)) * spin (s.val (a+j)))]
  simp [translateSpin, add_comm a i, add_comm a j]

lemma translate_row (J : Interaction V) (hJ : TranslationInvariant J) (a i : V) :
    rowSusceptibility J (a+i) = rowSusceptibility J i := by
  unfold rowSusceptibility
  symm
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro y
  exact (translate_corr J hJ a i y).symm

lemma translate_magnetization (a : V) (s : State (∅ : Finset V) (fun _ ↦ false)) :
    magnetization (translateSpin a s) = magnetization s := by
  unfold magnetization
  apply Fintype.sum_equiv (Equiv.addRight (-a))
  intro i
  simp [translateSpin, sub_eq_add_neg]

lemma row_pos (J : Interaction V) (hc : MonotoneBoundaryCoupling J) (i : V) :
    0 < rowSusceptibility J i := by
  have hd : corr J i i = 1 := by
    change (zeroLaw J).mean (fun s ↦ spin (s.val i) * spin (s.val i)) = 1
    simp only [← pow_two, spin_sq, (zeroLaw J).mean_const]
  have hsub := single_le_sum (f := corr J i) (fun j _ ↦ corr_nonneg J hc i j) (mem_univ i)
  rw [hd] at hsub
  exact zero_lt_one.trans_le hsub

/-- A finite two-sided bound that also gives the coefficient one in the dilute
regime. The upper bound holds for every invariant target and k-site mask;
the lower bound is attained by some k-site magnetization mask. -/
theorem translation_dilute_sandwich (J : Interaction V) (hd : DSS J)
    (hc : MonotoneBoundaryCoupling J) (hJ : TranslationInvariant J)
    (k : ℕ) (hk : 0 < k) (hN : k ≤ Fintype.card V) :
    let a := ((k : ℝ) / Fintype.card V) * rowSusceptibility J 0
    (∀ f : State (∅ : Finset V) (fun _ ↦ false) → ℝ,
      (∀ a s, f (translateSpin a s) = f s) → ∀ U : Finset V, U.card = k →
        clue (zeroLaw J) f U ≤ a) ∧
    ∃ U : Finset V, U.card = k ∧ a/(1+a) ≤ clue (zeroLaw J) magnetization U := by
  dsimp only
  let χ := rowSusceptibility J 0
  let N : ℝ := Fintype.card V
  have hp : 0 < χ := row_pos J hc 0
  have hN' : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hconst i : rowSusceptibility J i = χ := by
    simpa only [add_zero, χ] using translate_row J hJ i 0
  constructor
  · intro f hf U hU
    have h := translation_invariant_mask_clue J hd hc hJ f hf U
    rw [hU, constant_row_norm J hc hconst] at h
    exact h.trans (min_le_right _ _)
  · have hv : variance (zeroLaw J) magnetization = N * χ := by
      rw [magnetization_variance_rows]
      change ∑ i, rowSusceptibility J i = _
      simp [hconst, sum_const, nsmul_eq_mul, N]
    obtain ⟨U, hU, hcl⟩ := exists_magnetization_mask J k hk hN (hv.symm ▸ mul_pos hN' hp)
    refine ⟨U, hU, le_trans ?_ hcl⟩
    rw [hv]
    change (k/N*χ)/(1+k/N*χ) ≤ (N*χ)/(N*χ+N^2/k)
    apply le_of_eq
    field_simp
    ring

end Ising
