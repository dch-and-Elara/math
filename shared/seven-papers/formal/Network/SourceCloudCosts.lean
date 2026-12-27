import Network.SourceCloudCut
import Network.SourceCloudInformation
import Network.SourceSplitRegion
import Network.SourceLinearCosts

namespace Network.Source
open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology

theorem subcritical_fano_ray (q : ℕ) {K : Set ℝ} (hk : IsCompact K) {v x : ℝ}
    (hv : assouadDim K < v) (hv₀ : 0 < v) (hv₁ : v < 1) (hx : 0 < x) :
    ray (fanoIndex q) x (x*(v*3^q)) ∈ ExactRegion (indexDAG (fanoIndex q)) K := by
  let S := fanoIndex q
  let G := indexDAG S
  obtain ⟨g,hg⟩ := number_index_code (fanoNumbering q) (fanoPowerBinary q) (fanoPowerBinary_exact q)
  obtain ⟨f,hf⟩ := index_binary_diagram S g hg
  have hN := inv_pos.mpr (mul_pos hv₀ hx)
  have h := finite_discrete_assouad_upper G hk hv hv₀ hv₁ f hf hN
  have he : scaleSource G v⁻¹ (normalized G (fun _ => 1) (fun _ => 3^q) (v*x)⁻¹) =
      ray S x (x*(v*3^q)) := by
    apply Prod.ext
    · funext i
      change v⁻¹ * ((1:ℝ)/(v*x)⁻¹) = x
      rw [div_inv_eq_mul,one_mul,← mul_assoc,inv_mul_cancel₀ hv₀.ne',one_mul]
    · funext w
      change ((3^q:ℕ):ℝ)/(v*x)⁻¹ = x*(v*3^q)
      rw [div_inv_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
  rwa [he] at h

namespace Cloud

variable {A : Set ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (C : Cloud ν A)

theorem fano_robust_achieve (q : ℕ) (hc : IsCompact A) (hne : A.Nonempty)
    (hs : ν.support = A) (hd : dimH A < 1) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hcov : AssouadCover A a) :
    a*3^q ∈ symmetricCosts (fanoIndex q) (RobustRegion (indexDAG (fanoIndex q)) C.law) := by
  let S := fanoIndex q
  let G := indexDAG S
  let ε (n : ℕ) := 1/((n:ℝ)+2)
  let v (n : ℕ) := a + (1-a)*ε n
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε' (n : ℕ) : ε n < 1 := by unfold ε; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv (n : ℕ) : a < v n := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ha') (hε n))
  have hv' (n : ℕ) : v n < 1 := by
    unfold v
    linarith [mul_lt_mul_of_pos_left (hε' n) (sub_pos.mpr ha')]
  choose U V hU hV hUn hVn hDis hEq hMass hHead using fun n =>
    C.separated_head hc hne hs hd (hε n) (hε' n)
  let p (n : ℕ) := atomMass C.law (membershipBit (U n)) 1
  have hεlim : Tendsto ε atTop (𝓝 (0:ℝ)) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
    simpa [ε,Function.comp_def,Nat.cast_add,add_assoc,show (1:ℝ)+1 = 2 by norm_num] using h0
  have hp : Tendsto p atTop (𝓝 0) :=
    squeeze_zero (fun _ => atomMass_nonneg _ _ _) (fun n => (hMass n).le) hεlim
  have hvlim : Tendsto v atTop (𝓝 a) := by
    simpa [v] using (hεlim.const_mul (1-a)).const_add a
  let cost (n : ℕ) := (1-p n)*(v n*3^q) + (7:ℝ)^q*p n
  have hlim : Tendsto cost atTop (𝓝 (a*3^q)) := by
    simpa [cost] using ((hp.const_sub 1).mul (hvlim.mul_const ((3:ℝ)^q))).add (hp.const_mul ((7:ℝ)^q))
  have hm (n : ℕ) : C.law (U n ∪ V n)ᶜ = 0 := by
    rw [hEq n,← C.support hc hs]
    exact C.law.measure_compl_support
  have hcost (n : ℕ) : cost n ∈ symmetricCosts S (RobustRegion G C.law) := by
    obtain ⟨T,hT⟩ := hHead n
    have hdU : assouadDim (U n) ≤ a := csInf_le ⟨0,fun _ h => h.1⟩
      ⟨ha.le,cover_subset_translates ha.le hcov T hT⟩
    obtain ⟨γ,H⟩ := separated_split (hU n) (hV n) (hUn n) (hVn n) (hDis n)
    have hsum := atomMass_sum C.law H.meas
    rw [Fin.sum_univ_two] at hsum
    have heq : atomMass C.law (membershipBit (U n)) 0 = 1-p n := by
      change _ + p n = 1 at hsum
      linarith
    have hz : ∀ x > 0, ray S x (x*(v n*3^q)) ∈ ExactRegion G (U n) :=
      fun _ hx => subcritical_fano_ray q (hU n) (hdU.trans_lt (hv n)) (ha.trans (hv n)) (hv' n) hx
    simpa only [cost,← heq,p,Nat.cast_pow,Nat.cast_ofNat] using
      split_region H ((hU n).union (hV n)) (hm n) hz
  have hclosed : IsClosed (symmetricCosts S (RobustRegion G C.law)) := by
    change IsClosed ((ray S 1) ⁻¹' RobustRegion G C.law)
    exact isClosed_closure.preimage (by unfold ray; fun_prop)
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hcost)

end Cloud

/-- A translate-cloud version of the first singular law in §6.2. The
    independent offsets give an exact lower transfer at unchanged widths. -/
theorem first_singular_source (q : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let S := fanoIndex q
    let G := indexDAG S
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ ⟂ₘ volume ∧
      IsCompact μ.support ∧ dimH μ.support = ENNReal.ofReal a ∧ assouadDim μ.support = 1 ∧
      HasInformationDimension μ a ∧
      IsLeast (symmetricCosts S (RobustRegion G μ)) (a*3^q) ∧
      ∀ c ∈ symmetricCosts S (ExactRegion G μ.support), ((58:ℝ)/19)^q ≤ c := by
  let S := fanoIndex q
  let G := indexDAG S
  let r := Cantor.ratio a
  let A := Cantor.carrier r
  let ν := Cantor.fairLaw r
  obtain ⟨hr,hr',hpow⟩ := Cantor.ratio_spec ha ha'
  obtain ⟨hc,hν,hs,hna,_,hi,_,_⟩ := Cantor.fair_regions G ha ha'
  obtain ⟨hd,hz,_⟩ := Cantor.hausdorff_singular ha ha'
  let _ : IsProbabilityMeasure ν := hν
  let _ : NullSingletonClass ν := hna
  obtain ⟨C⟩ := cloud_exists ν hc hz
  have hne : A.Nonempty := range_nonempty _
  have hsupport := C.support hc hs
  have hK := C.closed_cloud hc
  have hdim := C.carrier_dim hne
  have hH : dimH A < 1 := by
    change dimH (Cantor.carrier r) < 1
    rw [hd,← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ha'
  refine ⟨C.law,inferInstance,C.atomless,?_,hsupport.symm ▸ hK,?_,hsupport.symm ▸ hdim,
    C.information hc hs hi,⟨?_,?_⟩,?_⟩
  · refine ⟨C.carrierᶜ,hK.measurableSet.compl,?_,?_⟩
    · rw [← hsupport]; exact C.law.measure_compl_support
    · rw [compl_compl]; exact C.carrier_null hz
  · rw [hsupport,C.carrier_hausdorff]
    exact hd
  · exact C.fano_robust_achieve q hc hne hs hH ha ha'
      ((Cantor.digits hr hr').cover hr (by linarith) ha.le (by simpa using hpow.symm))
  · intro c h
    exact (fair_fano_costs q ha ha').2.2 (C.robust_subset G h)
  · intro c h
    rw [hsupport] at h
    have hn : C.carrier.Nonempty := by
      obtain ⟨x,hx⟩ := hne
      exact ⟨0+x,C.mem_carrier (mem_insert _ _) hx⟩
    exact fano_exact_full q hn hK hdim h

#print axioms Network.Source.first_singular_source
end Network.Source
