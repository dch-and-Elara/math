import CapPacking.Geometry
import Lenses.CapGain
import Mathlib.Order.Disjointed

namespace Journal.CapPacking

open Set Metric MeasureTheory Filter Journal.KernelBound
open scoped BigOperators InnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
private theorem finite_sphere_partition {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (e : Fin n → UnitSphere E) (cell : Fin n → Set (UnitSphere E)),
      Function.Injective e ∧ Pairwise (Function.onFun Disjoint cell) ∧
      (∀ i, MeasurableSet (cell i)) ∧ (⋃ i, cell i) = univ ∧
      (∀ i, cell i ⊆ ball (e i) η) := by
  classical
  have : CompactSpace (UnitSphere E) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ (X := UnitSphere E)).finite_cover_balls hη
  let : Fintype ↥s := hs.fintype
  let index := (Fintype.equivFin ↥s).symm
  let e (i : Fin (Fintype.card ↥s)) : UnitSphere E := (index i).val
  let D (i : Fin (Fintype.card ↥s)) : Set (UnitSphere E) := ball (e i) η
  have hunion : (⋃ i, D i) = univ := by
    apply Set.eq_univ_of_univ_subset
    intro x hx
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hus, hxu⟩ := Set.mem_iUnion.mp hu
    refine Set.mem_iUnion.mpr ⟨index.symm ⟨u, hus⟩, ?_⟩
    simpa [D, e] using hxu
  refine ⟨_, e, disjointed D, Subtype.val_injective.comp index.injective,
    disjoint_disjointed D, ?_, iUnion_disjointed.trans hunion, fun i => disjointed_subset D i⟩
  intro i
  exact disjointedRec (p := MeasurableSet) (fun _ j ht => ht.diff isOpen_ball.measurableSet)
    isOpen_ball.measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem cell_subset_cap (a : ℝ) (ha : 1 < a) (z : E) (hz : 0 < ‖z‖)
    (e : UnitSphere E) (he : dist (a • (e : E)) z < 1) {η : ℝ} :
    ball e η ⊆ dotCap (direction z hz) (Real.cos (Real.arcsin (1 / a)) - η) := by
  intro x hx
  have he' := ball_point_in_cap a ha z hz e he
  change Real.cos (Real.arcsin (1 / a)) ≤ ⟪(direction z hz : E), (e : E)⟫_ℝ at he'
  change dist (x : E) (e : E) < η at hx
  rw [dist_comm] at hx
  have hi := real_inner_le_norm (direction z hz : E) ((e : E) - (x : E))
  rw [unit_norm, one_mul, ← dist_eq_norm, inner_sub_right] at hi
  change Real.cos (Real.arcsin (1 / a)) - η ≤ ⟪(direction z hz : E), (x : E)⟫_ℝ
  linarith

private theorem threshold_lt_one {a : ℝ} (ha : 1 < a) :
    Real.cos (Real.arcsin (1 / a)) < 1 := by
  rw [Real.cos_arcsin]
  have h : 0 < 1 / a := one_div_pos.mpr (zero_lt_one.trans ha)
  have hle : 1 / a ≤ 1 := (div_le_iff₀ (zero_lt_one.trans ha)).mpr (by simpa using ha.le)
  have hsq : (1 / a) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ h.le zero_le_one).mpr hle
  calc
    _ < √(1 : ℝ) := Real.sqrt_lt_sqrt (sub_nonneg.mpr hsq) (sub_lt_self 1 (pow_pos h 2))
    _ = 1 := Real.sqrt_one

private theorem enlargement_for_reciprocal (u : UnitSphere E) {b ε : ℝ}
    (hb : b < 1) (hε : 0 < ε) :
    ∃ η > 0, 1 / (sphereProbability E).real (dotCap u b) - ε ≤
      1 / (sphereProbability E).real (dotCap u (b - η)) := by
  have ht := (tendsto_cap_area_from_enlargement u b).inv₀ (cap_real_pos u hb).ne'
  have : (𝓝[Set.Ioi 0] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  have hlt : ∀ᶠ η in 𝓝[Set.Ioi 0] (0 : ℝ),
      ((sphereProbability E).real (dotCap u b))⁻¹ - ε <
      ((sphereProbability E).real (dotCap u (b - η)))⁻¹ :=
    ht.eventually (lt_mem_nhds (sub_lt_self _ hε))
  have hpos : ∀ᶠ η in 𝓝[Set.Ioi 0] (0 : ℝ), η ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨η, hη, hη'⟩ := (hpos.and hlt).exists
  exact ⟨η, hη, by simpa only [one_div] using hη'.le⟩

/-- Cell masses divided by the enlarged cap area give positive weights and capacity
    at most one in every open unit ball. -/
private theorem packing_at_enlargement (u : UnitSphere E) {a η : ℝ} (ha : 1 < a) (hη : 0 < η) :
    ∃ (n : ℕ) (e : Fin n → UnitSphere E) (w : Fin n → ℝ),
      Function.Injective e ∧ (∀ i, 0 < w i) ∧
      (∀ z : E, (∑ i ∈ Finset.univ.filter (fun i => dist (a • (e i : E)) z < 1), w i) ≤ 1) ∧
      (∑ i, w i) = 1 / (sphereProbability E).real
        (dotCap u (Real.cos (Real.arcsin (1 / a)) - η)) := by
  classical
  obtain ⟨m, e, cell, he, hdisj, hmeas, hunion, hcell⟩ := finite_sphere_partition (E := E) hη
  let μ := sphereProbability E
  let b := Real.cos (Real.arcsin (1 / a))
  let F := μ.real (dotCap u (b - η))
  have hF : 0 < F := cap_real_pos u ((sub_lt_self b hη).trans (threshold_lt_one ha))
  let mass (i : Fin m) := μ.real (cell i)
  have hmass : (∑ i, mass i) = 1 := by
    rw [← measureReal_iUnion_fintype hdisj hmeas, hunion]
    simp [Measure.real]
  have hcapacity (z : E) (t : Finset (Fin m))
      (ht : ∀ i ∈ t, dist (a • (e i : E)) z < 1) : (∑ i ∈ t, mass i) ≤ F := by
    by_cases hz : z = 0
    · subst z
      have ht' : t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := ht i hi
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans ha), unit_norm, mul_one] at h
        exact (not_lt_of_gt ha) h
      simpa [ht'] using hF.le
    · have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsubset : (⋃ i ∈ t, cell i) ⊆ dotCap (direction z hz') (b - η) := by
        intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
        exact cell_subset_cap a ha z hz' (e i) (ht i hit) (hcell i hxi)
      have hsum : μ.real (⋃ i ∈ t, cell i) = ∑ i ∈ t, mass i :=
        measureReal_biUnion_finset (fun _ _ _ _ hij => hdisj hij) (fun i _ => hmeas i)
      rw [← hsum]
      calc
        _ ≤ μ.real (dotCap (direction z hz') (b - η)) := measureReal_mono hsubset
        _ = F := cap_real_same_center (direction z hz') u (b - η)
  let keep : Finset (Fin m) := Finset.univ.filter (fun i => 0 < mass i)
  let index := (Fintype.equivFin ↥keep).symm
  let emb : Fin (Fintype.card ↥keep) ↪ Fin m :=
    ⟨fun i => (index i).val, Subtype.val_injective.comp index.injective⟩
  have hmap : Finset.univ.map emb = keep := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact (index j).property
    · intro hi
      exact Finset.mem_map.mpr ⟨index.symm ⟨i, hi⟩, Finset.mem_univ _,
        congrArg Subtype.val (index.apply_symm_apply ⟨i, hi⟩)⟩
  have hkeep : (∑ i ∈ keep, mass i) = ∑ i, mass i := by
    refine Finset.sum_subset (Finset.subset_univ keep) (fun i _ hi => ?_)
    have hle : mass i ≤ 0 := le_of_not_gt (fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    exact hle.antisymm (by exact ENNReal.toReal_nonneg)
  refine ⟨_, e ∘ emb, fun i => mass (emb i) / F, he.comp emb.injective, ?_, ?_, ?_⟩
  · intro i
    exact div_pos (Finset.mem_filter.mp (index i).property).2 hF
  · intro z
    let t := Finset.univ.filter (fun i => dist (a • (e (emb i) : E)) z < 1)
    change (∑ i ∈ t, mass (emb i) / F) ≤ 1
    rw [← Finset.sum_div, ← Finset.sum_map t emb mass, div_le_one hF]
    apply hcapacity z (t.map emb)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp hi).2
  · change (∑ i, mass (emb i) / F) = 1 / F
    rw [← Finset.sum_div, ← Finset.sum_map Finset.univ emb mass, hmap, hkeep, hmass]

/-- Finite-point discretization of the normalized spherical packing bound. -/
theorem exists_finite_sphere_packing (u : UnitSphere E) {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → UnitSphere E) (w : Fin n → ℝ),
      Function.Injective e ∧ (∀ i, 0 < w i) ∧
      (∀ z : E, (∑ i ∈ Finset.univ.filter (fun i => dist (a • (e i : E)) z < 1), w i) ≤ 1) ∧
      1 / (sphereProbability E).real (sphericalCap u (Real.arcsin (1 / a))) - ε ≤ ∑ i, w i := by
  obtain ⟨η, hη, hη'⟩ := enlargement_for_reciprocal u (threshold_lt_one ha) hε
  obtain ⟨n, e, w, he, hw, hcap, hweight⟩ := packing_at_enlargement u ha hη
  exact ⟨n, e, w, he, hw, hcap, hweight ▸ hη'⟩

private def referenceDirection (d : ℕ) (hd : 2 ≤ d) : UnitSphere (EuclideanSpace ℝ (Fin d)) :=
  ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩, by simp⟩

/-- The normalized area of the cap of angular radius `arcsin (1 / a)` in ambient dimension `d`. -/
def f_d (d : ℕ) (hd : 2 ≤ d) (a : ℝ) : ℝ :=
  (sphereProbability (EuclideanSpace ℝ (Fin d))).real
    (sphericalCap (referenceDirection d hd) (Real.arcsin (1 / a)))

theorem f_d_eq_sphere_cap (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (u : UnitSphere (EuclideanSpace ℝ (Fin d))) :
    f_d d hd a = (sphereProbability (EuclideanSpace ℝ (Fin d))).real
      (sphericalCap u (Real.arcsin (1 / a))) :=
  cap_real_same_center (referenceDirection d hd) u (Real.cos (Real.arcsin (1 / a)))

/-- `Lenses.General` uses an ambient dimension of `k + 3`. -/
theorem f_d_eq_lenses (k : ℕ) (hd : 2 ≤ k + 3) (a : ℝ) :
    f_d (k + 3) hd a = Journal.Lenses.General.capArea k (Real.cos (Real.arcsin (1 / a))) := rfl

theorem f_d_eq_lenses_four (a : ℝ) :
    f_d 4 (by decide) a = Journal.Lenses.capArea (Real.cos (Real.arcsin (1 / a))) := rfl

theorem f_d_pos (d : ℕ) (hd : 2 ≤ d) {a : ℝ} (ha : 1 < a) : 0 < f_d d hd a := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact cap_real_pos (referenceDirection d hd) (threshold_lt_one ha)

/-- Section 3 of the Gaussian-control paper. The finite packing has distinct unit vectors,
    positive weights, open-unit-ball capacity at most one, and total weight at least `1/f_d - ε`. -/
theorem exists_finite_cap_packing (d : ℕ) (hd : 2 ≤ d) {a ε : ℝ} (ha : 2 < a) (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ),
      Function.Injective e ∧ (∀ i, ‖e i‖ = 1) ∧ (∀ i, 0 < w i) ∧
      (∀ z : EuclideanSpace ℝ (Fin d),
        (∑ i ∈ Finset.univ.filter (fun i => dist (a • e i) z < 1), w i) ≤ 1) ∧
      1 / f_d d hd a - ε ≤ ∑ i, w i := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨n, e, w, he, hw, hcap, hweight⟩ :=
    exists_finite_sphere_packing (referenceDirection d hd) ((by norm_num : (1 : ℝ) < 2).trans ha) hε
  exact ⟨n, fun i => (e i).val, w, Subtype.val_injective.comp he, fun i => unit_norm (e i),
    hw, hcap, hweight⟩

end
end Journal.CapPacking

#print axioms Journal.CapPacking.exists_finite_sphere_packing
#print axioms Journal.CapPacking.f_d_eq_sphere_cap
#print axioms Journal.CapPacking.f_d_eq_lenses
#print axioms Journal.CapPacking.f_d_eq_lenses_four
#print axioms Journal.CapPacking.f_d_pos
#print axioms Journal.CapPacking.exists_finite_cap_packing
