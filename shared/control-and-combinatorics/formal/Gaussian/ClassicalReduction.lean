import Gaussian.PhysicalReduction
import ClassicalSets.Retention
import WindowSeparation.Geometry

namespace Journal.Gaussian
open MeasureTheory Set Filter Comparison Annulus ClassicalSets Concentration Replacement
  Window WindowSeparation
open scoped Topology ENNReal Function

variable {d : ℕ}
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

/-- Retained sets with admissible windows in source coordinates. -/
theorem deterministic_reduction (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ∃ η > (0 : ℝ), η < 1 ∧ ∃ ρ > (0 : ℝ), 1 < crossoverSlope σ-ρ ∧
      ∀ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1/8 → ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit,
        ∀ p : DeterministicPolicy d, NearGain σ γ t p.toNonSignaling →
        ∀ W : Set (Signal d), MeasurableSet W →
          W ⊆ radialAnnulus d (observationScale t) (crossoverSlope σ-ρ) (crossoverSlope σ+ρ) →
          let S := retainedSource σ η ε t p
          (affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal +
            (1-δ)*(centralReceiverSquare p.toNonSignaling W).toReal +
            (sourceTracking σ p S).toReal ≤
            effortGain σ t p.sender S + δ*(t*rareMassScale σ t) := by
  obtain ⟨η,hη,hη₁,ρ,hρ,hρ₁,h⟩ := physical_reduction d hs
  refine ⟨η,hη,hη₁,ρ,hρ,hρ₁,?_⟩
  intro γ hγ ε he he' δ hd
  filter_upwards [h γ hγ ε he he' δ hd] with t ht
  intro p hp W hW hS
  have h' := ht p.toNonSignaling hp W hW hS
  dsimp only at h'
  rw [retained_effort_eq,retained_tracking_eq _ _ _ _ _ hp.moments] at h'
  exact h'

/-- Removing empty components does not change the covered source set. -/
theorem nonempty_cover {n M : ℕ} (hn : n ≤ M) (p : DeterministicPolicy d)
    (S : Set (Signal d)) (σ t μ δ : ℝ)
    (z : Fin n → Signal d) (C : Fin n → Set (Signal d))
    (hm : ∀ i, MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hsub : (⋃ i, C i) ⊆ S)
    (hclose : ∀ i, ∀ x ∈ C i, dist (p.sender x) (z i) ≤ t^(1/8:ℝ))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j,
      μ*observationScale t ≤ dist (p.sender x) (p.sender y))
    (hl : (sourceLaw d σ).real (S \ ⋃ i, C i) * observationScale t ^ 2 ≤ δ*rareMassScale σ t) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ M ∧
      ∃ (w : I → Signal d) (U : I → Set (Signal d)),
      (∀ i, MeasurableSet (U i) ∧ (U i).Nonempty ∧ U i ⊆ S) ∧ Pairwise (Disjoint on U) ∧
      (∀ i, ∀ x ∈ U i, dist (p.sender x) (w i) ≤ t^(1/8:ℝ)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, μ*observationScale t ≤ dist (p.sender x) (p.sender y)) ∧
      (sourceLaw d σ).real (S \ ⋃ i, U i) * observationScale t ^ 2 ≤ δ*rareMassScale σ t := by
  classical
  let I := {i : Fin n // (C i).Nonempty}
  let U : I → Set (Signal d) := fun i => C i.1
  have hu : (⋃ i, U i) = ⋃ i, C i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i,h⟩ => ⟨i.1,h⟩,fun ⟨i,h⟩ => ⟨⟨i,x,h⟩,h⟩⟩
  have hcard : Fintype.card I ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  rw [Fintype.card_fin] at hcard
  refine ⟨I,inferInstance,hcard.trans hn,fun i => z i.1,U,?_,?_,fun i => hclose i.1,?_,?_⟩
  · exact fun i => ⟨hm i.1,i.2,fun x hx => hsub (mem_iUnion.mpr ⟨i.1,hx⟩)⟩
  · exact fun i j hij => hd (fun e => hij (Subtype.ext e))
  · exact fun i j hij => hsep i.1 j.1 (fun e => hij (Subtype.ext e))
  · rwa [hu]

theorem mode_slack {k ψ a M : ℝ} (ha : 0 < ψ) (hm : 0 ≤ M) (hk : M < k) :
    ∃ u > ψ, ∃ δ > (0 : ℝ), M*u + (2+a^2)*δ < k*ψ := by
  have hg : 0 < (k-M)*ψ := mul_pos (sub_pos.mpr hk) ha
  let s := (k-M)*ψ / (2*(M+2+a^2))
  have hs : 0 < s := by unfold s; positivity
  have h : s * (2*(M+2+a^2)) = (k-M)*ψ := div_mul_cancel₀ _ (by positivity)
  exact ⟨ψ+s,by linarith,s,hs,by linarith only [h,hg]⟩

theorem sum_mode_upper {I : Type} [Fintype I] (F R C : I → ℝ) {D E T U M u s δ a b : ℝ}
    (hcard : (Fintype.card I : ℝ) ≤ M) (hu : 0 < u) (hs : 0 < s) (hb : b ≤ δ)
    (hred : D + (1-b)*U + T ≤ E + b*s)
    (he : E ≤ (∑ i, F i) + (1+a^2)*δ*s)
    (hr : (∑ i, R i) ≤ T) (hc : ∑ i, C i = U)
    (hmode : ∀ i, F i - R i - (1-b)*C i ≤ u*s) :
    D ≤ (M*u+(2+a^2)*δ)*s := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmode i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hc,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  linarith only [hred,he,hr,h,mul_le_mul_of_nonneg_right hcard (mul_pos hu hs).le,
    mul_le_mul_of_nonneg_right hb hs.le]

#print axioms deterministic_reduction
#print axioms nonempty_cover
#print axioms sum_mode_upper
end Journal.Gaussian
