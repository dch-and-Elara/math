import Network.FormatApprox

namespace Network

open Set

/-- A bounded continuous scalar encoder on a Lusin compact set admits a
    finite cone approximation. Its slope is chosen for this particular
    compact set and accuracy. -/
theorem format_encoder_finite_cones {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ x ∈ K, |f x| ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (A : Finset X) (hA : A.Nonempty), 0 ≤ L ∧
      ∀ x ∈ K, dist (A.inf' hA (fun a => f a + L * dist x a)) (f x) ≤ ε := by
  have hu := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf)
  obtain ⟨δ,hδ,hU⟩ := hu (ε/4) (by positivity)
  let L := (2*R+1)/δ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let r := min δ (ε/(4*(L+1)))
  have hr : 0 < r := lt_min hδ (by positivity)
  obtain ⟨T,hTK,hT,hcov⟩ := hK.finite_cover_balls hr
  let A := hT.toFinset
  have hmem (a : X) (ha : a ∈ A) : a ∈ K := hTK (hT.mem_toFinset.mp ha)
  have hcover : K ⊆ ⋃ a ∈ A, Metric.ball a r := by simpa [A] using hcov
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨a₀,ha₀,_⟩ := mem_iUnion₂.mp (hcover hx₀)
  let hA : A.Nonempty := ⟨a₀,ha₀⟩
  refine ⟨L,A,hA,hL,fun x hx => ?_⟩
  rw [Real.dist_eq, abs_le]
  have hlo : f x-ε ≤ A.inf' hA (fun a => f a + L * dist x a) := by
    apply Finset.le_inf'
    intro a ha
    by_cases hd : dist x a < δ
    · have hb := hU x hx a (hmem a ha) hd
      rw [Real.dist_eq, abs_lt] at hb
      linarith only [hb.2,hε,mul_nonneg hL (dist_nonneg : 0 ≤ dist x a)]
    · have hfar := mul_le_mul_of_nonneg_left (le_of_not_gt hd) hL
      have he : L*δ = 2*R+1 := div_mul_cancel₀ _ hδ.ne'
      linarith only [hfar, he, (abs_le.mp (hbound x hx)).2,
        (abs_le.mp (hbound a (hmem a ha))).1, hε]
  have hhi : A.inf' hA (fun a => f a + L * dist x a) ≤ f x+ε := by
    obtain ⟨a,ha,hd⟩ := mem_iUnion₂.mp (hcover hx)
    have hd' : dist x a < r := hd
    have hb := hU x hx a (hmem a ha) (hd'.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hb
    have hcost : L * dist x a ≤ ε/4 := by
      have hnear : dist x a ≤ ε/(4*(L+1)) := hd'.le.trans (min_le_right _ _)
      calc
        _ ≤ L * (ε/(4*(L+1))) := mul_le_mul_of_nonneg_left hnear hL
        _ ≤ _ := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith only [hε]
    exact (Finset.inf'_le _ ha).trans (by linarith only [hb.1,hcost,hε])
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

#print axioms Network.format_encoder_finite_cones

end Network
