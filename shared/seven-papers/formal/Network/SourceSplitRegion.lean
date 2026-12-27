import Network.SourceSplitLimits
import Network.SourceCantorCosts

namespace Network.Source
open MeasureTheory Set

variable {s : ℕ} {S : SideInfo s} {A K : Set ℝ} {L : ℝ → Fin 2} {γ δ a c : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem split_region_slack (H : Split K A L γ) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hδ : 0 < δ) (ha : atomMass μ L 0 + δ < a)
    (hz : ray S a c ∈ ExactRegion (indexDAG S) A) :
    ray S 1 (c + (s*(atomMass μ L 1+δ) + s*δ)) ∈ RobustRegion (indexDAG S) μ := by
  let G := indexDAG S
  let U := {z : Rate G | ∃ i, z.1 i ≤ atomMass μ L 0 + δ}
  let f := fun z : Rate G => ray S 1 (z.2 (castWire S) + (s*(atomMass μ L 1+δ) + s*δ))
  have hc : IsClosed U := by
    simp only [U,Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) continuous_const
  have hf : Continuous f := by unfold f ray; fun_prop
  have hr : IsClosed (RobustRegion G μ) := isClosed_closure
  have sub : ExactLimits G A ⊆ U ∪ f ⁻¹' RobustRegion G μ := by
    intro z h
    refine or_iff_not_imp_left.mpr fun hu => subset_closure ?_
    exact split_limits H hK hμ hδ h (fun i => lt_of_not_ge fun hi => hu ⟨i,hi⟩)
  rcases closure_minimal sub (hc.union (hr.preimage hf)) hz with h | h
  · obtain ⟨i,hi⟩ := h
    exact (ha.not_ge hi).elim
  · exact h

/-- Region form of sorting and padding. Only the law's masses enter the
    cost of this construction. No rate-uniform gain over the outer closure. -/
theorem split_region (H : Split K A L γ) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hz : ∀ a > 0, ray S a (a*c) ∈ ExactRegion (indexDAG S) A) :
    atomMass μ L 0 * c + s * atomMass μ L 1 ∈ symmetricCosts S (RobustRegion (indexDAG S) μ) := by
  let p := atomMass μ L 0
  let q := atomMass μ L 1
  let f (δ : ℝ) := ray S 1 ((p+2*δ)*c + (s*(q+δ)+s*δ))
  have hf : Continuous f := by unfold f ray; fun_prop
  have h : MapsTo f (Ioi 0) (RobustRegion (indexDAG S) μ) := by
    intro δ hδ
    have hd : 0 < δ := hδ
    have hp : 0 ≤ p := atomMass_nonneg μ L 0
    exact split_region_slack H hK hμ hd (by change p + δ < p + 2*δ; linarith)
      (hz (p+2*δ) (by positivity))
  have hc : IsClosed (RobustRegion (indexDAG S) μ) := isClosed_closure
  have he := h.closure hf (show (0:ℝ) ∈ closure (Ioi (0:ℝ)) by simp)
  rw [hc.closure_eq] at he
  change ray S 1 (p*c+s*q) ∈ RobustRegion (indexDAG S) μ
  simpa only [f,mul_zero,add_zero] using he

theorem split_fano (q : ℕ) (H : Split K A L γ) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hA : IsCompact A) (hd : assouadDim A = a) (ha : 0 < a) (hu : a < 1) :
    atomMass μ L 0 * (a*3^q) + (7:ℝ)^q * atomMass μ L 1 ∈
      symmetricCosts (fanoIndex q) (RobustRegion (indexDAG (fanoIndex q)) μ) := by
  have h (x : ℝ) (hx : 0 < x) :
      ray (fanoIndex q) x (x*(a*3^q)) ∈ ExactRegion (indexDAG (fanoIndex q)) A := by
    rw [assouad_subcritical_region _ hA (by rwa [hd]) (by rwa [hd]),hd]
    have he : scaleSource (indexDAG (fanoIndex q)) a (ray (fanoIndex q) x (x*(a*3^q))) =
        ray (fanoIndex q) (a*x) (3^q*(a*x)) := by
      simp only [ray,scaleSource]
      congr 2
      ext; ring
    rw [Set.mem_preimage,he]
    exact fano_ray_achieve q (mul_pos ha hx)
  simpa using split_region H hK hμ h

#print axioms Network.Source.split_region
#print axioms Network.Source.split_fano
end Network.Source
