import Network.SourceSeparation
import Network.SourceVectorEntropy
import Network.SourceDyadicContext
import Network.SourceMixtureCosts
import Network.SourceLinearSupport

namespace Network.Source
open Filter Set MeasureTheory
open scoped ENNReal _root_.Topology

theorem fano_information_cost (q : ℕ) {K : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) {α a c : ℝ} (hα : 0 < α) (hI : HasInformationDimension μ α)
    (hc : ray (fanoIndex q) a c ∈ RobustRegion (indexDAG (fanoIndex q)) μ) :
    (3:ℝ)^q*(α*a) ≤ c := by
  have hz := index_entropy_region hK hμ hα hI hc
  exact fano_ray_lower q hz

theorem fano_dyadic_cost (A : Align.Inputs) (hP : FinitePinsker) (q : ℕ) {K : Set ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (h : Tendsto (fun m : ℕ => maximalDyadicEntropy μ m / m) atTop (𝓝 1))
    {z : Rate (indexDAG (fanoIndex q))} {a : ℝ}
    (hz : z ∈ RobustRegion (indexDAG (fanoIndex q)) μ) (ha : ∀ i, a ≤ z.1 i) :
    ((58:ℝ)/19)^q*a ≤ z.2 (castWire (fanoIndex q)) :=
  fano_uniform_vector_dag A q (dyadic_entropy_region _ hK hμ hP h hz) ha

/-- Below the uniform-source lower bound the total gain budget tends to infinity.
    A bounded subsequence would itself transfer to the uniform source. -/
theorem cantor_gains_diverge (A : Align.Inputs) (q : ℕ)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr' : ∀ j, r j < 1/2) (ht : Tendsto r atTop (𝓝 (1/2)))
    {d : ℕ → Fin (7^q) → ℕ} {b : ℕ → Fin (7^q+1) → ℕ} {N : ℕ → ℝ}
    {L : ℕ → Fin (7^q+1) → NNReal} {f : ∀ j, Analog (indexDAG (fanoIndex q)) (d j) (b j)}
    (hL : ∀ j, Gains (indexDAG (fanoIndex q)) (L j) (f j)) (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    {c : ℝ} (hc : Tendsto (fun j => normalized (indexDAG (fanoIndex q)) (d j) (b j) (N j)) atTop
      (𝓝 (ray (fanoIndex q) 1 c))) (hbelow : c < ((58:ℝ)/19)^q)
    (he : Tendsto (fun j => normalizedMSE (indexDAG (fanoIndex q)) (Cantor.fairLaw (r j)) (f j)) atTop (𝓝 0)) :
    Tendsto (fun j => ∑ v, L j v) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  by_contra h
  obtain ⟨k,hk,hkL⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  have hkt : Tendsto k atTop atTop := hk.tendsto_atTop
  have hfix (j : ℕ) : Gains (indexDAG (fanoIndex q)) (fun _ => C) (f (k j)) := by
    intro v
    apply (hL (k j) v).weaken
    exact (Finset.single_le_sum (f := L (k j)) (fun _ _ => zero_le) (Finset.mem_univ v)).trans
      (le_of_not_ge (hkL j))
  exact hbelow.not_ge (uniform_limit_cost A q (fun j => hr (k j)) (fun j => hr' (k j)) (ht.comp hkt)
    hfix (fun j => hN (k j)) (hNt.comp hkt) (hc.comp hkt) (he.comp hkt))

theorem fano_linear_on_support (q : ℕ) {K : Set ℝ} {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : y ≠ x)
    {d : Fin (7^q) → ℕ} {b : Fin (7^q+1) → ℕ} (f : Linear (indexDAG (fanoIndex q)) d b)
    (hf : Exact (indexDAG (fanoIndex q)) K (fun v => f v)) {a : ℕ} (ha : ∀ i, a ≤ d i) :
    ((58:ℝ)/19)^q*(a:ℝ) ≤ b 0 := by
  have he := linear_exact_of_two_points (indexDAG (fanoIndex q)) f hx hy hxy hf
  obtain ⟨g,hg⟩ := extract_index_linear (A := fanoPower q) (fanoNumbering q) f he ha
  exact fanoPower_linear_width_lower q g hg

theorem real_thin_totally_disconnected {K : Set ℝ} (h : dimH K < 1) :
    volume K = 0 ∧ IsTotallyDisconnected K := by
  have hz : volume K = 0 := by
    have hh := hausdorffMeasure_of_dimH_lt (s := K) (d := (1:NNReal)) (by simpa using h)
    simpa only [NNReal.coe_one,hausdorffMeasure_real] using hh
  refine ⟨hz,isTotallyDisconnected_iff_lt.mpr fun x _ y _ hxy => ?_⟩
  by_contra h
  have hsub : Ioo x y ⊆ K := fun z hz => not_not.mp fun hn => h ⟨z,hn,hz⟩
  have hh : volume (Ioo x y) = 0 := measure_mono_null hsub hz
  rw [Real.volume_Ioo] at hh
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hh

theorem fano_mixture_gap_users (q : ℕ) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let S := fanoIndex q
    let G := indexDAG S
    ∃ p c : ℝ, 0 < p ∧ p < 1 ∧ 0 < c ∧
      c ∈ symmetricCosts S (RobustRegion G (mixedLaw α p 2 3)) ∧
      ∀ b ∈ symmetricCosts S (ExactRegion G (mixedLaw α p 2 3).support),
        (((7^q : ℕ):ℝ) ^ Real.logb 7 (58/57))/2 ≤ b/c := by
  obtain ⟨p,c,hp,hp',hc,hw,he⟩ := mixture_gap q hα hα'
  have h7 : (7:ℝ) ^ Real.logb 7 (58/57) = 58/57 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hpw : ((↑(7^q : ℕ):ℝ) ^ Real.logb 7 (58/57)) = (58/57:ℝ)^q := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num),mul_comm,
      Real.rpow_mul (by norm_num),h7,Real.rpow_natCast]
  refine ⟨p,c,hp,hp',hc,hw,fun b hb => ?_⟩
  rw [hpw]
  exact he b hb

#print axioms Network.Source.fano_information_cost
#print axioms Network.Source.fano_dyadic_cost
#print axioms Network.Source.cantor_gains_diverge
#print axioms Network.Source.fano_linear_on_support
#print axioms Network.Source.real_thin_totally_disconnected
#print axioms Network.Source.fano_mixture_gap_users
end Network.Source
