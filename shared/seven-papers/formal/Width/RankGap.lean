import Width.RankDensity

open scoped BigOperators Classical

namespace Width

variable {A H : Type*} [Fintype A] [Fintype H]

/-- A density of marked cuts bounds the language whenever every marked
    cut has a uniformly bounded number of nonempty residuals. -/
theorem bounded_residual_cut_gap (ts : ThetaGauge.TarskiSeidenberg.{0})
    {r : A → A → Prop} {τ δ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hr : ∀ a, r a a) (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (hδ : 0 < δ) (W : ℕ) (hW : 1 ≤ W) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (n : ℕ) (L : Set (List A)) (hL : ∀ w ∈ L, w.length = n),
      IndependentLanguage r L →
      ∀ cuts : Finset ℕ, cuts ⊆ Finset.range (n+1) →
      (∀ i ∈ cuts, Fintype.card (CutState (residualEdges A n) n (residualStart L hL)
        (residualFinish A n) i) ≤ W) →
      δ * (n+1 : ℝ) ≤ (cuts.card : ℝ) →
      (Fintype.card (LanguageWord n L) : ℝ) ≤ C * R^n := by
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := fixed_width_density_gap ts Rep hr hτ hc hδ W hW
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro n L hL hI cuts hcuts hwidth hd
  have hs : cuts ⊆ narrowCuts (residualEdges A n) n (residualStart L hL) (residualFinish A n) W :=
    fun i hi => Finset.mem_filter.mpr ⟨hcuts hi,hwidth i hi⟩
  rw [← acceptedWord_residual_card hL]
  exact hgap _ _ n _ _ (residual_code hL hI)
    (hd.trans (by exact_mod_cast Finset.card_le_card hs))

/-- Uniform exponential gap for a positive density of bounded-rank indicator
    unfoldings. The field and coordinate order enter after the constants. -/
theorem unfolding_rank_density_gap (ts : ThetaGauge.TarskiSeidenberg.{0})
    {r : A → A → Prop} {τ δ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hr : ∀ a, r a a) (hτ : 0 < τ) (hc : ConjugateAbove τ) (hδ : 0 < δ) (R₀ : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (K : Type*) [Field K] (n : ℕ) (L : Set (List A)) (π : Equiv.Perm (Fin n)),
      IndependentLanguage r L →
      δ*(n+1 : ℝ) ≤ (((Finset.range (n+1)).filter
        (fun i => (indicatorUnfolding K (orderedLanguage n L π) n i).rank ≤ R₀)).card : ℝ) →
      (Fintype.card (LanguageWord n L) : ℝ) ≤ C * R^n := by
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := bounded_residual_cut_gap ts Rep hr hτ hc hδ (2^R₀)
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro K _ n L π hI hd
  let L' := orderedLanguage n L π
  let cuts := (Finset.range (n+1)).filter (fun i => (indicatorUnfolding K L' n i).rank ≤ R₀)
  rw [← orderedLanguage_card π]
  exact hgap n L' (orderedLanguage_length π) (independentLanguage_ordered hI π) cuts
    (Finset.filter_subset _ _) (fun i hi =>
      (residual_row_card_le_rank (K := K) L' n i (orderedLanguage_length π)).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Finset.mem_filter.mp hi).2)) hd

theorem rectangle_rank_density_gap (ts : ThetaGauge.TarskiSeidenberg.{0})
    {r : A → A → Prop} {τ δ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hr : ∀ a, r a a) (hτ : 0 < τ) (hc : ConjugateAbove τ) (hδ : 0 < δ) (R₀ : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (n : ℕ) (L : Set (List A)) (π : Equiv.Perm (Fin n)),
      IndependentLanguage r L →
      δ*(n+1 : ℝ) ≤ (((Finset.range (n+1)).filter
        (fun i => HasRectangleCover (orderedLanguage n L π) n i R₀)).card : ℝ) →
      (Fintype.card (LanguageWord n L) : ℝ) ≤ C * R^n := by
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ := bounded_residual_cut_gap ts Rep hr hτ hc hδ (2^R₀)
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _))
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro n L π hI hd
  let L' := orderedLanguage n L π
  let cuts := (Finset.range (n+1)).filter (fun i => HasRectangleCover L' n i R₀)
  rw [← orderedLanguage_card π]
  exact hgap n L' (orderedLanguage_length π) (independentLanguage_ordered hI π) cuts
    (Finset.filter_subset _ _) (fun i hi =>
      residual_row_card_le_rectangle L' n i R₀ (orderedLanguage_length π)
        (Finset.mem_filter.mp hi).2) hd

#print axioms unfolding_rank_density_gap
#print axioms rectangle_rank_density_gap

end Width
