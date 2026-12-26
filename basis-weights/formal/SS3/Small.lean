import SS3.Defs

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G]

/-- A basis and a choice of one weight for each of its elements give a basis sum. -/
theorem sums_nonempty (M : Matroid E) (W : E → Set G) (hv : Valid W) :
    (sums M W).Nonempty := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  let hfin : B.Finite := Set.toFinite B
  let f : E → G := fun e => (hv e).choose
  refine ⟨∑ e ∈ hfin.toFinset, f e, hfin.toFinset, ?_, f, ?_, rfl⟩
  · simpa only [Set.Finite.coe_toFinset] using hB
  · exact fun e _ => (hv e).choose_spec

/-- The fine bound holds in ranks zero and one for every valid system of weights. -/
theorem fineBound_rank_le_one [Finite G] (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hr : rank M ≤ 1) : FineBound M W := by
  classical
  have hRankFin : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
  have hRank : M.eRank ≤ (1 : ℕ∞) :=
    (ENat.natCast_toNat hRankFin).ge.trans (ENat.natCast_le_natCast.mpr hr)
  have hFibreRank (g : G) : rk M (fibre W g) ≤ rank M :=
    ENat.toNat_le_toNat (M.eRk_le_eRank _) hRankFin
  let hs : (sums M W).Finite := Set.toFinite _
  -- A positive-rank fibre contains an independent singleton, which is a basis.
  have hSupport : Function.support (fun g => rk M (fibre W g)) ⊆
      (hs.toFinset : Set G) := by
    intro g hg
    have hpos : 1 ≤ rk M (fibre W g) := Nat.one_le_iff_ne_zero.mpr hg
    have hFibre : (1 : ℕ∞) ≤ M.eRk (fibre W g) :=
      (ENat.natCast_le_natCast.mpr hpos).trans (ENat.natCast_toNat_le_self _)
    obtain ⟨I, hIX, hI, hcard⟩ := Matroid.le_eRk_iff.mp hFibre
    have hBase : M.IsBase I :=
      hI.isBase_of_eRk_ge (Set.toFinite I) (by rwa [hI.eRk_eq_encard, hcard])
    obtain ⟨e, rfl⟩ := Set.encard_eq_one.mp hcard
    apply hs.mem_toFinset.mpr
    refine ⟨({e} : Finset E), ?_, fun _ => g, ?_, by simp⟩
    · simpa only [Finset.coe_singleton] using hBase
    · intro x hx
      exact hIX (by simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using hx)

  have hMass : mass M W ≤ (sums M W).ncard * rank M := calc
    mass M W = ∑ g ∈ hs.toFinset, rk M (fibre W g) :=
      finsum_eq_sum_of_support_subset _ hSupport
    _ ≤ ∑ _g ∈ hs.toFinset, rank M := Finset.sum_le_sum fun g _ => hFibreRank g
    _ = (sums M W).ncard * rank M := by
      rw [Set.ncard_eq_toFinset_card _ hs]
      simp

  unfold FineBound
  rcases Nat.eq_zero_or_pos (rank M) with hzero | hpos
  · have hSize : 0 < (sums M W).ncard := (Set.ncard_pos hs).mpr (sums_nonempty M W hv)
    simp only [hzero, Nat.mul_zero] at hMass
    omega
  · have hone : rank M = 1 := by omega
    simp only [hone, Nat.mul_one] at hMass
    omega

end SS3
