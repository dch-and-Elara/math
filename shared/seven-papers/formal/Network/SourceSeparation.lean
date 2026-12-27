import Network.SourceSecondLaw
import Network.SourceCloudCosts
import Network.SourceUniformLimit
import Network.SourceAlignRates
import Network.SourceBalancedEntropy

namespace Network.Source
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

theorem raw_broadcast_cost {s : ℕ} (S : SideInfo s) (K : Set ℝ) :
    (s:ℝ) ∈ symmetricCosts S (ExactRegion (indexDAG S) K) := by
  let G := indexDAG S
  let d := fun _ : Fin s => 1
  let b := fun _ : Fin (s+1) => s
  let F : Analog G d b := Fin.cases
    (motive := fun v => Inputs G (fun i => Block (d i)) (fun w => Block (outputDim G d b w)) v →
      Block (outputDim G d b v))
    (fun p i => p.1 ⟨i,Finset.mem_univ (i : Fin s)⟩ 0)
    (fun i p _ => p.2 ⟨0,by simp [G,indexDAG]⟩ i)
  have hF : Exact G K F := by
    intro x _ v j hj
    cases v using Fin.cases with
    | zero => simp [G,indexDAG] at hj
    | succ i =>
      have he : i = j := by simpa [G,indexDAG] using hj
      subst j
      rw [run_ports]
      ext k
      change run G F x 0 i = x i (Fin.cast (show outputDim G d b i.succ = 1 from rfl) k)
      rw [show Fin.cast (show outputDim G d b i.succ = 1 from rfl) k = 0 from Subsingleton.elim _ _,
        run_ports]
      rfl
  have hL : Gains G (fun _ => 1) F := by
    intro v
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul]
    cases v using Fin.cases with
    | zero =>
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro i
      let j : G.raw 0 := ⟨i,Finset.mem_univ (i : Fin s)⟩
      exact (dist_le_pi_dist (x.1 j) (y.1 j) 0).trans
        ((dist_le_pi_dist x.1 y.1 j).trans (le_max_left _ _))
    | succ i =>
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro k
      let j : G.incoming i.succ := ⟨0,by simp [G,indexDAG]⟩
      exact (dist_le_pi_dist (x.2 j) (y.2 j) i).trans
        ((dist_le_pi_dist x.2 y.2 j).trans (le_max_right _ _))
  have h := subset_closure (finite_exact_mem_limits G F hF hL (N := 1) one_pos)
  have he : normalized G d b 1 = ray S 1 (s:ℝ) := by
    apply Prod.ext <;> funext i <;> simp [normalized,ray,d,b]
  rwa [he] at h

theorem fano_balanced_information_cost (q : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) {a c : ℝ} (ha : 0 < a) (hd : HasInformationDimension μ a)
    (hc : c ∈ closure (FormatBalancedDAGLimits (fanoIndex q) μ)) : (3:ℝ)^q*a ≤ c := by
  refine balanced_entropy_rate_lower (by positivity : 0 < (7:ℕ)^q) hμ ha hd ?_ hc
  intro d b f _ hf
  obtain ⟨g,hg⟩ := unnumber_index_code (S := fanoPower q) (fanoNumbering q) f hf
  have hh := fanoPower_binary_width_lower q g (by rw [graph_probability_one g hg]; norm_num)
  exact_mod_cast hh

theorem second_singular_source (A : Align.Inputs) (q : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let S := fanoIndex q
    let G := indexDAG S
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ ⟂ₘ volume ∧
      IsCompact μ.support ∧ dimH μ.support = ENNReal.ofReal a ∧ assouadDim μ.support = 1 ∧
      HasInformationDimension μ a ∧
      (∀ c ∈ symmetricCosts S (RobustRegion G μ), ((58:ℝ)/19)^q ≤ c) ∧
      (∀ c ∈ symmetricCosts S (ExactRegion G μ.support), ((58:ℝ)/19)^q ≤ c) := by
  let S := fanoIndex q
  let G := indexDAG S
  obtain ⟨μ,hμ,hn,hs,hc,hH,hA,hi,hr⟩ := Cantor.Varying.second_source G ha ha'
  let _ : IsProbabilityMeasure μ := hμ
  refine ⟨μ,hμ,hn,hs,hc,hH,hA,hi,fun _ h => fano_uniform_robust A q (hr h),?_⟩
  intro c h
  have hne : μ.support.Nonempty := by
    by_contra h
    have he := μ.measure_compl_support
    rw [Set.not_nonempty_iff_eq_empty.mp h,compl_empty,measure_univ] at he
    exact one_ne_zero he
  exact fano_exact_full q hne hc hA h

theorem first_second_gap (q : ℕ) {a : ℝ} (ha' : a < 1) :
    a*(3:ℝ)^q < ((58:ℝ)/19)^q := by
  calc
    _ < (3:ℝ)^q := mul_lt_of_lt_one_left (by positivity) ha'
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem equal_dimension_separation (A : Align.Inputs) (q : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let S := fanoIndex q
    let G := indexDAG S
    let dimensions (μ : Measure ℝ) := IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ ⟂ₘ volume ∧
      IsCompact μ.support ∧ dimH μ.support = ENNReal.ofReal a ∧ assouadDim μ.support = 1 ∧
      HasInformationDimension μ a
    ∃ μ₁ μ₂ : Measure ℝ, dimensions μ₁ ∧ dimensions μ₂ ∧
      IsLeast (symmetricCosts S (RobustRegion G μ₁)) (a*3^q) ∧
      (∀ c ∈ symmetricCosts S (RobustRegion G μ₂), (a:ℝ)*3^q < c) ∧
      (7:ℝ)^q ∈ symmetricCosts S (RobustRegion G μ₂) ∧
      ∀ μ ∈ ({μ₁,μ₂} : Set (Measure ℝ)),
        ∀ c ∈ symmetricCosts S (ExactRegion G μ.support), ((58:ℝ)/19)^q ≤ c := by
  obtain ⟨μ₁,hp₁,hn₁,hs₁,hc₁,hh₁,ha₁,hi₁,hr₁,he₁⟩ := first_singular_source q ha ha'
  obtain ⟨μ₂,hp₂,hn₂,hs₂,hc₂,hh₂,ha₂,hi₂,hr₂,he₂⟩ := second_singular_source A q ha ha'
  refine ⟨μ₁,μ₂,⟨hp₁,hn₁,hs₁,hc₁,hh₁,ha₁,hi₁⟩,⟨hp₂,hn₂,hs₂,hc₂,hh₂,ha₂,hi₂⟩,hr₁,
    fun c h => (first_second_gap q ha').trans_le (hr₂ c h),?_,?_⟩
  · let _ : IsProbabilityMeasure μ₂ := hp₂
    exact exactRegion_subset_robustRegion _ hc₂.measurableSet μ₂.measure_compl_support
      (by simpa only [symmetricCosts,Set.mem_ofPred_eq,Nat.cast_pow,Nat.cast_ofNat] using
        raw_broadcast_cost (fanoIndex q) μ₂.support)
  · intro μ h c hc
    rcases h with h | h
    · change μ = μ₁ at h
      subst μ
      exact he₁ c hc
    · change μ = μ₂ at h
      subst μ
      exact he₂ c hc

/-- At a rate below the robust uniform-source bound, contractions approaching
    one half cannot have one collection of local gains controlling the whole
    sequence, with vanishing normalized error under their own Cantor laws. -/
theorem uniform_limit_cost (A : Align.Inputs) (q : ℕ)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr' : ∀ j, r j < 1/2) (ht : Tendsto r atTop (𝓝 (1/2)))
    {d : ℕ → Fin (7^q) → ℕ} {b : ℕ → Fin (7^q+1) → ℕ} {N : ℕ → ℝ}
    {L : Fin (7^q+1) → NNReal} {f : ∀ j, Analog (indexDAG (fanoIndex q)) (d j) (b j)}
    (hL : ∀ j, Gains (indexDAG (fanoIndex q)) L (f j)) (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    {c : ℝ} (hc : Tendsto (fun j => normalized (indexDAG (fanoIndex q)) (d j) (b j) (N j)) atTop
      (𝓝 (ray (fanoIndex q) 1 c)))
    (he : Tendsto (fun j => normalizedMSE (indexDAG (fanoIndex q)) (Cantor.fairLaw (r j)) (f j))
      atTop (𝓝 0)) : ((58:ℝ)/19)^q ≤ c := by
  exact fano_uniform_robust A q (subset_closure
    (Cantor.uniform_limit (indexDAG (fanoIndex q)) hr hr' ht hL hN hNt hc he))

theorem fair_cost_approaches_uniform (q : ℕ) :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j ∧ a j < 1) ∧
      Tendsto (fun j => Cantor.ratio (a j)) atTop (𝓝 (1/2)) ∧
      Tendsto (fun j => a j*(3:ℝ)^q) atTop (𝓝 ((3:ℝ)^q)) ∧
      ∀ j, IsLeast (symmetricCosts (fanoIndex q) (RobustRegion (indexDAG (fanoIndex q))
        (Cantor.fairLaw (Cantor.ratio (a j))))) (a j*3^q) := by
  let a (j : ℕ) := 1 - 1/((j:ℝ)+2)
  have ha (j : ℕ) : 0 < a j ∧ a j < 1 := by
    have h : 1 < (j:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h),sub_lt_self _ (by positivity)⟩
  have hd := (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
  have ha' : Tendsto a atTop (𝓝 1) := by
    simpa [a,Function.comp_def,Nat.cast_add,add_assoc,show (1:ℝ)+1 = 2 by norm_num] using hd.const_sub 1
  have hR : Tendsto (fun j => Cantor.ratio (a j)) atTop (𝓝 (1/2)) := by
    have hi := ha'.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    have hp := (Real.continuous_const_rpow (a := 2) (by norm_num)).continuousAt.tendsto.comp hi
    have hlim : Tendsto (fun j => (2:ℝ)^(a j)⁻¹) atTop (𝓝 2) := by
      simpa [Function.comp_def] using hp
    simpa [Cantor.ratio] using hlim.inv₀ (by norm_num : (2:ℝ) ≠ 0)
  exact ⟨a,ha,hR,by simpa using ha'.mul_const ((3:ℝ)^q),
    fun j => (fair_fano_costs q (ha j).1 (ha j).2).2⟩

#print axioms Network.Source.second_singular_source
#print axioms Network.Source.equal_dimension_separation
#print axioms Network.Source.uniform_limit_cost
#print axioms Network.Source.fair_cost_approaches_uniform
#print axioms Network.Source.fano_balanced_information_cost
end Network.Source
