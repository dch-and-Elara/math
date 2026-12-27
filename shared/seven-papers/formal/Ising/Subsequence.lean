import Ising.Sequence

namespace Ising

open Filter

theorem unbounded_has_divergent_subsequence (a : ℕ → ℝ) (ha : ∀ C, ∃ n, C < a n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ a (φ n)) atTop atTop := by
  classical
  have hf (k : ℕ) : ∃ᶠ n in atTop, (k : ℝ) ≤ a n := by
    rw [frequently_atTop']
    intro N
    obtain ⟨M, hM⟩ := ((Finset.range (N+1)).image a).finite_toSet.bddAbove
    obtain ⟨n, hn⟩ := ha (max M k)
    have hN : N < n := by
      by_contra! hh
      have hle := hM (Finset.mem_image_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_of_le hh)))
      exact (not_lt_of_ge (hle.trans (le_max_left _ _))) hn
    exact ⟨n, hN, (le_max_right _ _).trans hn.le⟩
  obtain ⟨φ, hm, hφ⟩ := extraction_forall_of_frequently hf
  exact ⟨φ, hm, tendsto_atTop_mono hφ (tendsto_natCast_atTop_atTop (R := ℝ))⟩

end Ising
