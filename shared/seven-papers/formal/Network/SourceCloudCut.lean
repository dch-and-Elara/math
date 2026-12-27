import Network.SourceCloudMeasure
import Network.SourceMixture

namespace Network.Source
open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology

/-- A subset of finitely many translates has the same covering upper exponent.
    Balls in the cover can have their centers outside the subset. -/
theorem cover_subset_translates {A B : Set ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : AssouadCover A u) (T : Finset ℝ) (hB : B ⊆ ⋃ t ∈ T, (fun x => t+x) '' A) :
    AssouadCover B u := by
  classical
  obtain ⟨c,hc,h⟩ := h
  refine ⟨(T.card+1)*c*2^u,by positivity,?_⟩
  intro x _ R r hr hR
  have ht (t : ℝ) : ∃ J : Finset ℝ, (J.card : ℝ) ≤ c*(2*R/r)^u ∧
      ∀ z ∈ (fun y => t+y) '' A ∩ Metric.closedBall x R, ∃ w ∈ J, dist z w ≤ r := by
    by_cases hn : ((fun y => t+y) '' A ∩ Metric.closedBall x R).Nonempty
    · obtain ⟨_,⟨a,ha,rfl⟩,hb⟩ := hn
      have hR' : r < 2*R := by linarith
      obtain ⟨J,hJ,hcov⟩ := h a ha (2*R) r hr hR'
      refine ⟨J.image (fun y => t+y),(Nat.cast_le.mpr Finset.card_image_le).trans hJ,?_⟩
      rintro _ ⟨⟨z,hz,rfl⟩,hz'⟩
      have hza : dist z a ≤ 2*R := by
        rw [← dist_add_left t z a]
        calc
          _ ≤ dist (t+z) x + dist x (t+a) := dist_triangle _ _ _
          _ ≤ R+R := add_le_add hz' (by rwa [dist_comm])
          _ = _ := by ring
      obtain ⟨w,hw,hd⟩ := hcov z ⟨hz,hza⟩
      exact ⟨t+w, Finset.mem_image_of_mem _ hw, by rwa [dist_add_left]⟩
    · exact ⟨∅, by simpa using mul_nonneg hc.le (Real.rpow_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (hr.trans hR).le) hr.le) _),
        fun z hz => (hn ⟨z,hz⟩).elim⟩
  choose J hJ hcov using ht
  refine ⟨T.biUnion J,?_,?_⟩
  · calc
      _ ≤ ∑ t ∈ T, ((J t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ T, c*(2*R/r)^u := Finset.sum_le_sum fun t _ => hJ t
      _ ≤ _ := by
        have hR₀ : 0 < R/r := div_pos (hr.trans hR) hr
        rw [Finset.sum_const,nsmul_eq_mul,show 2*R/r = 2*(R/r) by ring,
          Real.mul_rpow (by norm_num) hR₀.le]
        have he : 0 ≤ c * (2:ℝ)^u * (R/r)^u := by positivity
        linarith
  · intro z hz
    obtain ⟨t,ht,hz'⟩ := mem_iUnion₂.mp (hB hz.1)
    obtain ⟨w,hw,hd⟩ := hcov t z ⟨hz',hz.2⟩
    exact ⟨w,Finset.mem_biUnion.mpr ⟨t,ht,hw⟩,hd⟩

namespace Cloud

variable {A : Set ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (C : Cloud ν A)

/-- A compact clopen piece of the support outside a neighborhood of the
    limiting set captures arbitrarily much mass and meets only finitely many rows. -/
theorem separated_head (hc : IsCompact A) (hne : A.Nonempty) (hs : ν.support = A)
    (hd : dimH A < 1) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ U V : Set ℝ, IsCompact U ∧ IsCompact V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      U ∪ V = C.carrier ∧ atomMass C.law (membershipBit U) 1 < ε ∧
      ∃ T : Finset ℝ, U ⊆ ⋃ t ∈ T, (fun x => t+x) '' A := by
  classical
  let f (x : ℝ) := Metric.infDist x A
  have hLip : LipschitzWith 1 f := Metric.lipschitz_infDist_pt A
  let W (n : ℕ) := {x : ℝ | 1/(n+1:ℝ) < f x}
  have hW (n : ℕ) : MeasurableSet (W n) := measurableSet_lt measurable_const hLip.continuous.measurable
  have hm : Monotone W := by
    intro i j hij x hx
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij :
      (i:ℝ)+1 ≤ (j:ℝ)+1)).trans_lt hx
  have hU : ⋃ n, W n = Aᶜ := by
    ext x
    rw [mem_iUnion,mem_compl_iff,hc.isClosed.mem_iff_infDist_zero hne]
    refine ⟨fun ⟨n,hn⟩ => ne_of_gt ((by positivity : 0 < 1/(n+1:ℝ)).trans hn),?_⟩
    intro hx
    have hp : 0 < f x := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hx)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)).exists
  have hlim : Tendsto (fun n => C.law (W n)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := C.law) hm
    rwa [hU,(prob_compl_eq_one_iff hc.measurableSet).mpr (C.law_null_original hc)] at ht
  have hp : ENNReal.ofReal (1-ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds hp)).exists
  have hdim : dimH (f '' C.carrier) < 1 := by
    apply (hLip.dimH_image_le _).trans_lt
    rwa [C.carrier_hausdorff]
  have hdense : Dense (f '' C.carrier)ᶜ := dense_compl_of_dimH_lt_finrank (by simpa using hdim)
  obtain ⟨t,ht',ht⟩ := hdense.inter_open_nonempty (Ioo 0 (1/(n+1:ℝ))) isOpen_Ioo
    (nonempty_Ioo.mpr (by positivity))
  let U := C.carrier ∩ {x | t ≤ f x}
  let V := C.carrier ∩ {x | f x ≤ t}
  have hK := C.closed_cloud hc
  have hUc : IsCompact U := hK.inter_right (isClosed_le continuous_const hLip.continuous)
  have hVc : IsCompact V := hK.inter_right (isClosed_le hLip.continuous continuous_const)
  have hUV : U ∪ V = C.carrier := by ext x; simp [U,V,← and_or_left,le_total]
  have hdis : Disjoint U V := disjoint_left.mpr fun x hx hy => ht ⟨x,hx.1,le_antisymm hy.2 hx.2⟩
  have hae : ∀ᵐ x ∂C.law, x ∈ C.carrier := by
    rw [← C.support hc hs]
    exact C.law.support_mem_ae
  have hsub : C.law (W n) ≤ C.law U := by
    apply measure_mono_ae
    filter_upwards [hae] with x hx hxn
    exact ⟨hx,ht'.2.le.trans (le_of_lt hxn)⟩
  have hUn : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hsub
    exact (hn.trans_le hsub).not_ge zero_le
  obtain ⟨a,ha⟩ := hne
  have hVn : V.Nonempty := ⟨a,by simpa using C.mem_carrier (t := 0) (mem_insert _ _) ha,
    (Metric.infDist_zero_of_mem ha).trans_le ht'.1.le⟩
  refine ⟨U,V,hUc,hVc,hUn,hVn,hdis,hUV,?_,?_⟩
  · have h0 : atomMass C.law (membershipBit U) 0 = (C.law U).toReal := by
      rw [atomMass,show membershipBit U ⁻¹' {0} = U from Set.ext fun _ => membership_zero]
    have hs := atomMass_sum C.law (show Measurable (membershipBit U) from
      Measurable.ite hUc.measurableSet measurable_const measurable_const)
    rw [Fin.sum_univ_two,h0] at hs
    have hh := ENNReal.toReal_strict_mono (measure_ne_top C.law U) (hn.trans_le hsub)
    rw [ENNReal.toReal_ofReal (by linarith)] at hh
    linarith
  · obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul 2 |>.eventually (gt_mem_nhds (by simpa using ht'.1))).exists
    refine ⟨(head N).image C.point,?_⟩
    rintro x ⟨hx,hfx⟩
    obtain ⟨⟨z,y⟩,⟨hz,hy⟩,rfl⟩ := hx
    change z ∈ C.shifts at hz
    change t ≤ f (z+y) at hfx
    rcases hz with hz | ⟨i,rfl⟩
    · subst z
      have hf : f y = 0 := Metric.infDist_zero_of_mem hy
      rw [zero_add,hf] at hfx
      exact (ht'.1.not_ge hfx).elim
    · have hi : i.1 < N := by
        by_contra h
        have hb := (C.small i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp h)) (by norm_num : (0:ℝ) ≤ 2))
        have hh := (Metric.infDist_le_dist_of_mem hy (x := C.point i+y))
        rw [Real.dist_eq,add_sub_cancel_right,abs_of_pos (C.pos i)] at hh
        exact (hb.trans_lt hN).not_ge (hfx.trans hh)
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ (head_mem.mpr hi),y,hy,rfl⟩

#print axioms Network.Source.Cloud.separated_head
end Cloud
end Network.Source
