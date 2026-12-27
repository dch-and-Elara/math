import Network.SourceVaryingCantor

namespace Network.Cantor.Varying.Profile
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

variable (P : Profile)

def prefixBits (w : Fin n → Fin 2) : Bits := fun k => if h : k < n then w ⟨k,h⟩ else 0

noncomputable def cell (n : ℕ) (w : Fin n → Fin 2) : Set ℝ :=
  Icc (P.leftEnd (prefixBits w) n) (P.leftEnd (prefixBits w) n + P.len n)

theorem mem_own_cell (x : Bits) (n : ℕ) : P.point x ∈ P.cell n (fun i => x i.val) := by
  unfold cell
  rw [P.prefix_eq (x := prefixBits (fun i : Fin n => x i.val)) (y := x) (fun i hi => by simp [prefixBits,hi])]
  exact P.point_interval x n

theorem cells_disjoint (n : ℕ) : Pairwise (fun u v => Disjoint (P.cell n u) (P.cell n v)) := by
  classical
  intro u v h
  have hn : ∃ i, i < n ∧ prefixBits u i ≠ prefixBits v i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i.val,i.isLt,by simpa [prefixBits,i.isLt] using hi⟩
  let i := Nat.find hn
  have hi := (Nat.find_spec hn).1
  have hd := (Nat.find_spec hn).2
  have hp : SamePrefix (prefixBits u) (prefixBits v) i := by
    intro j hj
    by_contra hne
    exact Nat.find_min hn hj ⟨hj.trans hi,hne⟩
  have he := P.prefix_eq hp
  have hx := P.nested_prefix (prefixBits u) (Nat.succ_le_of_lt hi)
  have hy := P.nested_prefix (prefixBits v) (Nat.succ_le_of_lt hi)
  rw [P.prefix_step,P.len_succ] at hx hy
  have hd' : (prefixBits u i).val ≠ (prefixBits v i).val := fun e => hd (Fin.ext e)
  have ha := (prefixBits u i).isLt
  have hb := (prefixBits v i).isLt
  have hg : 0 < (1-2*P.ratio i)*P.len i := mul_pos (by linarith [P.sep i]) (P.len_pos i)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change P.leftEnd (prefixBits u) n ≤ z ∧ z ≤ P.leftEnd (prefixBits u) n + P.len n at hz
  change P.leftEnd (prefixBits v) n ≤ z ∧ z ≤ P.leftEnd (prefixBits v) n + P.len n at hz'
  rcases (show (prefixBits u i).val = 0 ∧ (prefixBits v i).val = 1 ∨
      (prefixBits u i).val = 1 ∧ (prefixBits v i).val = 0 by omega) with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [hu,Nat.cast_zero,zero_mul,add_zero] at hx
    rw [hv,Nat.cast_one,one_mul] at hy
    unfold weight at hy
    linarith [hx.2,hy.1,hz.2,hz'.1]
  · rw [hv,Nat.cast_zero,zero_mul,add_zero] at hy
    rw [hu,Nat.cast_one,one_mul] at hx
    unfold weight at hx
    linarith [hx.1,hy.2,hz.1,hz'.2]

theorem cell_mass (n : ℕ) (w : Fin n → Fin 2) : P.law (P.cell n w) = ((2:ℝ≥0∞)⁻¹)^n := by
  have he : P.point ⁻¹' P.cell n w = Set.pi (↑(Finset.range n)) (fun i => {prefixBits w i}) := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_range,mem_singleton_iff]
    have hown := P.mem_own_cell x n
    refine ⟨fun h i hi => ?_,fun h => ?_⟩
    · have he : (fun k : Fin n => x k.val) = w := by
        by_contra hn
        exact (Set.disjoint_left.mp (P.cells_disjoint n hn)) hown h
      simpa [prefixBits,hi] using congrFun he ⟨i,hi⟩
    · have he : (fun k : Fin n => x k.val) = w := by
        funext i
        simpa [prefixBits,i.isLt] using h i.val i.isLt
      rwa [he] at hown
  unfold law
  rw [Measure.map_apply P.continuous_point.measurable (show MeasurableSet (P.cell n w) from
    measurableSet_Icc), he, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp

theorem law_supported : P.law P.carrierᶜ = 0 := by
  rw [law,Measure.map_apply P.continuous_point.measurable P.compact.measurableSet.compl]
  simp [carrier]

theorem support_eq : P.law.support = P.carrier := by
  apply Set.Subset.antisymm
  · exact Measure.support_subset_of_isClosed P.compact.isClosed (mem_ae_iff.mpr P.law_supported)
  · rintro _ ⟨x,rfl⟩
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
    have hlim : Tendsto P.len atTop (𝓝 0) := squeeze_zero (fun i => (P.len_pos i).le) P.len_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    let w : Fin n → Fin 2 := fun i => x i.val
    have hsub : P.cell n w ⊆ U := by
      intro y hy
      have hx := P.mem_own_cell x n
      change P.point x ∈ P.cell n w at hx
      apply hball
      rw [Metric.mem_ball,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩).trans_lt hn
    have hmass : 0 < P.law (P.cell n w) := by
      rw [P.cell_mass]
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_pos.mpr (by norm_num)).ne')
    exact hmass.trans_le (measure_mono hsub)

theorem atomless : NullSingletonClass P.law := by
  constructor
  intro y
  by_cases hy : y ∈ P.carrier
  · obtain ⟨x,rfl⟩ := hy
    have hle (n : ℕ) : P.law {P.point x} ≤ ((2:ℝ≥0∞)⁻¹)^n :=
      (measure_mono (singleton_subset_iff.mpr (P.mem_own_cell x n))).trans_eq (P.cell_mass _ _)
    have hlim : Tendsto (fun n : ℕ => ((2:ℝ≥0∞)⁻¹)^n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) zero_le
  · exact measure_mono_null (singleton_subset_iff.mpr hy) P.law_supported

#print axioms Network.Cantor.Varying.Profile.cells_disjoint
#print axioms Network.Cantor.Varying.Profile.support_eq
end Network.Cantor.Varying.Profile
