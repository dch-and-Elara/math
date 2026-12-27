import Network.SlidingLower

namespace Network
open Set MeasureTheory

variable {K : Set ℝ} {ρ : ℝ} {p : ℕ}

namespace SourceDigits

noncomputable def prefixEquiv (p j : ℕ) :=
  Fintype.equivFin (Fin j → Fin p)

noncomputable def prefixLabel (S : SourceDigits K p ρ) (j : ℕ) (x : ℝ) :=
  prefixEquiv p j (fun i => S.tag x i.val)

theorem prefixLabel_iff (S : SourceDigits K p ρ) (j : ℕ) (x y : ℝ) :
    S.prefixLabel j x = S.prefixLabel j y ↔ SamePrefix (S.tag x) (S.tag y) j := by
  unfold prefixLabel
  rw [Equiv.apply_eq_iff_eq]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.isLt⟩

theorem prefix_gap (S : SourceDigits K p ρ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (j : ℕ) (x y : ℝ) (hx : x ∈ K) (hy : y ∈ K) (h : S.prefixLabel j x ≠ S.prefixLabel j y) :
    S.c * ρ^j ≤ dist x y := by
  rw [Ne, prefixLabel_iff, SamePrefix] at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ'.le hi.le)
    S.c_pos.le).trans (S.lower x hx y hy i he)

noncomputable def truncateLabel (p j : ℕ)
    (a : Fin (Fintype.card (Fin (j+1) → Fin p))) :=
  prefixEquiv p j fun i => (prefixEquiv p (j+1)).symm a i.castSucc

theorem truncate_card (p j : ℕ) (a : Fin (Fintype.card (Fin j → Fin p))) :
    (fiberFinset (truncateLabel p j) a).card ≤ p := by
  let e := prefixEquiv p (j+1)
  let f (z : ↥(fiberFinset (truncateLabel p j) a)) := e.symm z.val (Fin.last j)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply e.symm.injective
    have h := ((mem_fiberFinset _ _ _).mp x.property).trans
      ((mem_fiberFinset _ _ _).mp y.property).symm
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact he
    · exact congrFun ((prefixEquiv p j).injective h) k
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi

open Classical in
noncomputable def partitions (S : SourceDigits K p ρ) (hp : 0 < p) (hK : MeasurableSet K)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : SeparatedPartitions K where
  size j := Fintype.card (Fin j → Fin p)
  label j x := if x ∈ K then S.prefixLabel j x else S.prefixLabel j 0
  parent := truncateLabel p
  measurable_label j := by
    have hc : Continuous (fun x : K => S.prefixLabel j x.val) := by
      apply continuous_def.mpr
      intro U _
      apply Metric.isOpen_iff.mpr
      intro x hx
      refine ⟨S.c * ρ^j, mul_pos S.c_pos (pow_pos hρ _), fun y hy => ?_⟩
      have he : S.prefixLabel j y.val = S.prefixLabel j x.val :=
        by_contra fun hn => (S.prefix_gap hρ hρ' j _ _ y.property x.property hn).not_gt hy
      exact show S.prefixLabel j y.val ∈ U from he.symm ▸ (show S.prefixLabel j x.val ∈ U from hx)
    apply measurable_of_restrict_of_restrict_compl hK
    · change Measurable (fun x : K => if x.val ∈ K then _ else _)
      simp only [Subtype.coe_prop,ite_true]
      exact hc.measurable
    · change Measurable (fun x : ↥(Kᶜ) => if x.val ∈ K then _ else _)
      have ho (x : ↥(Kᶜ)) : x.val ∉ K := x.property
      simp only [ite_eq_right (ho _)]
      exact measurable_const
  on_support j x hx := by
    simp [hx,truncateLabel,prefixLabel]
  lambda := ρ
  lambda_pos := hρ
  lambda_lt_one := hρ'
  separation := S.c
  separation_pos := S.c_pos
  diameter := S.C
  diameter_nonneg := S.C_nonneg
  diam_bound j x y hx hy h := S.upper x hx y hy j ((S.prefixLabel_iff j x y).mp
    (by simpa only [ite_eq_left hx,ite_eq_left hy] using h))
  gap_bound j x y hx hy h := S.prefix_gap hρ hρ' j x y hx hy
    (by simpa only [ite_eq_left hx,ite_eq_left hy] using h)
  branching := p
  branching_pos := hp
  branch_bound := truncate_card p

end SourceDigits

theorem assouad_partitions (hK : IsCompact K) (hα : assouadDim K < 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ T : SeparatedPartitions K, T.lambda = ρ := by
  obtain ⟨u,hu,hu'⟩ := exists_between hα
  obtain ⟨hn,hc⟩ := assouad_cover_above hu
  obtain ⟨A,D,_,_,h⟩ := separated_source_digits hK hn hu' hc
  obtain ⟨S⟩ := h ρ hρ hρ'
  exact ⟨S.partitions (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    hK.measurableSet hρ hρ', rfl⟩

#print axioms Network.assouad_partitions

end Network
