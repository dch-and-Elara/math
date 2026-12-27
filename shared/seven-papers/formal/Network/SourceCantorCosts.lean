import Network.SourceAcyclic
import Network.SourceHausdorff

namespace Network.Source
open Set

theorem fano_ray_achieve (q : ℕ) {a : ℝ} (ha : 0 < a) :
    ray (fanoIndex q) a ((3:ℝ)^q*a) ∈ DiscreteRegion (indexDAG (fanoIndex q)) := by
  obtain ⟨g,hg⟩ := number_index_code (fanoNumbering q) (fanoPowerBinary q) (fanoPowerBinary_exact q)
  simpa using index_binary_ray (fanoIndex q) g hg (inv_pos.mpr ha)

theorem fano_scaled_cost (q : ℕ) {a : ℝ} (ha : 0 < a) :
    let S := fanoIndex q
    let G := indexDAG S
    IsLeast (symmetricCosts S ((scaleSource G a) ⁻¹' DiscreteRegion G)) (a*3^q) ∧
    IsLeast (symmetricCosts S ((scaleSource G a) ⁻¹' DiscreteVanishingRegion G)) (a*3^q) := by
  let S := fanoIndex q
  let G := indexDAG S
  have he (c : ℝ) : scaleSource G a (ray S 1 c) = ray S a c := by simp [ray,scaleSource]
  have h : scaleSource G a (ray S 1 (a*3^q)) ∈ DiscreteRegion G := by
    rw [he,mul_comm a]
    exact fano_ray_achieve q ha
  have hl (c : ℝ) (hc : scaleSource G a (ray S 1 c) ∈ DiscreteVanishingRegion G) :
      a*3^q ≤ c := by
    rw [he] at hc
    rw [mul_comm a]
    exact fano_ray_lower q hc
  exact ⟨⟨h,fun c hc => hl c (discreteRegion_subset_vanishing G hc)⟩,
    ⟨discreteRegion_subset_vanishing G h,fun c => hl c⟩⟩

/-- 607 Theorem 4(1). Symmetric cost is the intersection with all source
    rates one and the actual sole broadcast wire at the indicated cost. -/
theorem fair_fano_costs (q : ℕ) {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    let S := fanoIndex q
    let G := indexDAG S
    let r := Cantor.ratio a
    IsLeast (symmetricCosts S (ExactRegion G (Cantor.carrier r))) (a*3^q) ∧
    IsLeast (symmetricCosts S (RobustRegion G (Cantor.fairLaw r))) (a*3^q) := by
  obtain ⟨_,_,_,_,_,_,he,hr⟩ := Cantor.fair_regions (indexDAG (fanoIndex q)) ha hu
  dsimp only
  rw [he,hr]
  exact fano_scaled_cost q ha

#print axioms Network.Source.fair_fano_costs
end Network.Source
