import Network.Subcritical

namespace Network

open Set

variable {s n : ℕ} (G : Topology s n) {K : Set ℝ}

/-- At Assouad dimension zero, any given finite feasible discrete diagram can be
    used with arbitrarily small positive multiples of its wire budgets at its
    original normalized source rates. -/
theorem zero_dimension_positive_budgets (hK : IsCompact K) (hα : assouadDim K = 0)
    {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Discrete G d b 2 2) (hf : ZeroError G f)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) (hε₁ : ε < 1) :
    ((normalized G d b N).1, fun w => ε * (normalized G d b N).2 w) ∈ ExactRegion G K := by
  have h := finite_discrete_assouad_upper G hK (v := ε) (by rwa [hα]) hε hε₁
    f hf (div_pos hN hε)
  have he : scaleSource G ε⁻¹ (normalized G d b (N/ε)) =
      ((normalized G d b N).1, fun w => ε * (normalized G d b N).2 w) := by
    apply Prod.ext
    · funext i
      simp only [scaleSource, normalized]
      field_simp
    · funext w
      simp only [scaleSource, normalized]
      field_simp
  exact he ▸ h

#print axioms Network.zero_dimension_positive_budgets

end Network
