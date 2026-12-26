import SS3.Theorem
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-! The matroid on copies associated with a homogeneous M-convex support. -/

open Set
open scoped BigOperators

namespace SS3

variable {ι : Type*} {r : ℕ}

/-- Move one unit from coordinate `i` to coordinate `j`. The exchange axiom
uses this operation only when the source coordinate is positive. -/
noncomputable def mConvexTransfer (a : ι → ℕ) (i j : ι) : ι → ℕ := by
  classical
  exact fun k => (a k - (if k = i then 1 else 0)) + (if k = j then 1 else 0)

/-- A nonempty homogeneous support with the one-sided Brändén–Huh exchange axiom. -/
structure HomogeneousMConvex [Fintype ι] (F : Set (ι → ℕ)) (r : ℕ) : Prop where
  nonempty : F.Nonempty
  degree : ∀ a ∈ F, ∑ i, a i = r
  exchange : ∀ ⦃a b⦄, a ∈ F → b ∈ F → ∀ i, b i < a i →
    ∃ j, a j < b j ∧ mConvexTransfer a i j ∈ F

/-- The copy count in each coordinate. -/
noncomputable def convexCopyCounts (B : Set (ι × Fin r)) (i : ι) : ℕ :=
  (B ∩ Prod.fst ⁻¹' {i}).ncard

private theorem convexCopyCounts_coe [DecidableEq ι] (B : Finset (ι × Fin r)) (i : ι) :
    convexCopyCounts (B : Set (ι × Fin r)) i = (B.filter fun e => e.1 = i).card := by
  rw [← Set.ncard_coe_finset, convexCopyCounts]
  apply congrArg Set.ncard
  ext e
  simp

private theorem convexCopyCounts_swap [Finite ι] {B : Set (ι × Fin r)}
    {x y : ι × Fin r} (hx : x ∈ B) (hy : y ∉ B) :
    convexCopyCounts (insert y (B \ {x})) = mConvexTransfer (convexCopyCounts B) x.1 y.1 := by
  classical
  funext k
  let C : Set (ι × Fin r) := Prod.fst ⁻¹' {k}
  have hremove : ((B \ {x}) ∩ C).ncard =
      (B ∩ C).ncard - (if k = x.1 then 1 else 0) := by
    by_cases hk : k = x.1
    · have hxC : x ∈ C := hk.symm
      rw [ite_eq_left hk, show (B \ {x}) ∩ C = (B ∩ C) \ {x} by ext; simp; tauto]
      exact Set.ncard_sdiff_singleton_of_mem ⟨hx, hxC⟩
    · have hxC : x ∉ C := fun h => hk h.symm
      rw [ite_eq_right hk, Nat.sub_zero]
      congr 1
      ext z
      have hz : z ∈ C → z ≠ x := fun hz hzx => hxC (hzx ▸ hz)
      simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hz h.2⟩, h.2⟩⟩
  change (insert y (B \ {x}) ∩ C).ncard =
    (B ∩ C).ncard - (if k = x.1 then 1 else 0) + (if k = y.1 then 1 else 0)
  rw [← hremove]
  by_cases hk : k = y.1
  · have hyC : y ∈ C := hk.symm
    have hy' : y ∉ (B \ {x}) ∩ C := fun h => hy h.1.1
    rw [ite_eq_left hk, Set.insert_inter_of_mem hyC, Set.ncard_insert_of_notMem hy']
  · have hyC : y ∉ C := fun h => hk h.symm
    rw [ite_eq_right hk, Nat.add_zero, Set.insert_inter_of_notMem hyC]

/-- Every vector whose coordinates are bounded by the number of available copies
is realized by taking the first `a i` copies of each coordinate. -/
theorem exists_convexCopyCounts (a : ι → ℕ) (ha : ∀ i, a i ≤ r) :
    ∃ B : Set (ι × Fin r), convexCopyCounts B = a := by
  refine ⟨{e | e.2.val < a e.1}, ?_⟩
  funext i
  let f (t : Fin (a i)) : ι × Fin r := (i, t.castLE (ha i))
  have hf : Function.Injective f := fun x y h => Fin.ext (congrArg (fun z => z.2.val) h)
  have hrange : {e : ι × Fin r | e.2.val < a e.1} ∩ Prod.fst ⁻¹' {i} = range f := by
    ext ⟨k, t⟩
    constructor
    · rintro ⟨ht, hk⟩
      change k = i at hk
      subst k
      exact ⟨⟨t.val, ht⟩, rfl⟩
    · rintro ⟨u, hu⟩
      rw [← hu]
      exact ⟨u.isLt, rfl⟩
  rw [convexCopyCounts, hrange, Set.ncard_range_of_injective hf, Nat.card_fin]

variable [Fintype ι] {F : Set (ι → ℕ)}

theorem HomogeneousMConvex.coord_le (hF : HomogeneousMConvex F r) {a : ι → ℕ}
    (ha : a ∈ F) (i : ι) : a i ≤ r := by
  classical
  rw [← hF.degree a ha]
  exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Finiteness follows from the fixed degree and the finite index type. -/
theorem HomogeneousMConvex.finite (hF : HomogeneousMConvex F r) : F.Finite := by
  refine (Set.finite_range (fun a : ι → Fin (r + 1) => fun i => (a i).val)).subset ?_
  intro a ha
  exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le (hF.coord_le ha i)⟩, rfl⟩

private theorem convexCopy_exchange (hF : HomogeneousMConvex F r) :
    Matroid.ExchangeProperty (fun B : Set (ι × Fin r) => convexCopyCounts B ∈ F) := by
  intro B B' hB hB' x hx
  have hreplace (j : ι) (h : convexCopyCounts B j < convexCopyCounts B' j ∨
      (j = x.1 ∧ convexCopyCounts B j ≤ convexCopyCounts B' j)) :
      ∃ y ∈ B' \ B, y.1 = j := by
    by_contra! hn
    have hsub : B' ∩ Prod.fst ⁻¹' {j} ⊆ B ∩ Prod.fst ⁻¹' {j} := by
      intro y hy
      exact ⟨by_contradiction fun hyB => hn y ⟨hy.1, hyB⟩ hy.2, hy.2⟩
    rcases h with h | ⟨rfl, h⟩
    · exact (Nat.not_le_of_gt h) (Set.ncard_le_ncard hsub)
    · have hstrict : B' ∩ Prod.fst ⁻¹' {x.1} ⊂ B ∩ Prod.fst ⁻¹' {x.1} :=
        lt_of_le_not_ge hsub (fun hrev => hx.2 (hrev ⟨hx.1, rfl⟩).1)
      exact (Nat.not_le_of_gt (Set.ncard_lt_ncard hstrict)) h
  by_cases hi : convexCopyCounts B' x.1 < convexCopyCounts B x.1
  · obtain ⟨j, hj, hex⟩ := hF.exchange hB hB' x.1 hi
    obtain ⟨y, hy, hyj⟩ := hreplace j (Or.inl hj)
    refine ⟨y, hy, ?_⟩
    change convexCopyCounts (insert y (B \ {x})) ∈ F
    rwa [convexCopyCounts_swap hx.1 hy.2, hyj]
  · obtain ⟨y, hy, hyx⟩ := hreplace x.1 (Or.inr ⟨rfl, Nat.le_of_not_gt hi⟩)
    refine ⟨y, hy, ?_⟩
    change convexCopyCounts (insert y (B \ {x})) ∈ F
    have hpos : 0 < convexCopyCounts B x.1 :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx.1, rfl⟩
    have hself : mConvexTransfer (convexCopyCounts B) x.1 x.1 = convexCopyCounts B := by
      classical
      funext k
      by_cases hk : k = x.1
      · subst k
        simpa [mConvexTransfer] using Nat.sub_add_cancel hpos
      · simp [mConvexTransfer, hk]
    rwa [convexCopyCounts_swap hx.1 hy.2, hyx, hself]

/-- The copy matroid on the full ground set `ι × Fin r`. -/
noncomputable def convexCopyMatroid (hF : HomogeneousMConvex F r) : Matroid (ι × Fin r) :=
  Matroid.ofIsBaseOfFinite (E := univ) (Set.toFinite _)
    (fun B => convexCopyCounts B ∈ F)
    (by
      obtain ⟨a, ha⟩ := hF.nonempty
      obtain ⟨B, rfl⟩ := exists_convexCopyCounts a (hF.coord_le ha)
      exact ⟨B, ha⟩)
    (convexCopy_exchange hF) (fun _ _ => Set.subset_univ _)

@[simp] theorem convexCopyMatroid_ground (hF : HomogeneousMConvex F r) :
    (convexCopyMatroid hF).E = univ := rfl

@[simp] theorem convexCopyMatroid_isBase_iff (hF : HomogeneousMConvex F r)
    (B : Set (ι × Fin r)) : (convexCopyMatroid hF).IsBase B ↔ convexCopyCounts B ∈ F := Iff.rfl

/-- Every support vector is the count vector of a basis. -/
theorem exists_isBase_convexCopyCounts (hF : HomogeneousMConvex F r) {a : ι → ℕ} (ha : a ∈ F) :
    ∃ B, (convexCopyMatroid hF).IsBase B ∧ convexCopyCounts B = a := by
  obtain ⟨B, rfl⟩ := exists_convexCopyCounts a (hF.coord_le ha)
  exact ⟨B, (convexCopyMatroid_isBase_iff hF B).mpr ha, rfl⟩

/-- The total count on a coordinate group is the number of selected copies in that group. -/
theorem sum_convexCopyCounts_group (B : Set (ι × Fin r)) (J : Finset ι) :
    ∑ i ∈ J, convexCopyCounts B i = (B ∩ Prod.fst ⁻¹' (J : Set ι)).ncard := by
  classical
  let s := (Set.toFinite B).toFinset
  have hs : (s : Set (ι × Fin r)) = B := Set.Finite.coe_toFinset _
  have hfilter : ((s.filter fun e => e.1 ∈ J) : Set (ι × Fin r)) =
      B ∩ Prod.fst ⁻¹' (J : Set ι) := by
    rw [← hs]
    ext e
    simp
  rw [← hfilter, Set.ncard_coe_finset, ← hs]
  simp_rw [convexCopyCounts_coe]
  exact Finset.sum_card_fiberwise_eq_card_filter s J Prod.fst

private theorem sum_convexCopyCounts (B : Set (ι × Fin r)) :
    ∑ i, convexCopyCounts B i = B.ncard := by
  simpa using sum_convexCopyCounts_group B Finset.univ

@[simp] theorem convexCopyMatroid_rank (hF : HomogeneousMConvex F r) :
    rank (convexCopyMatroid hF) = r := by
  obtain ⟨B, hB⟩ := (convexCopyMatroid hF).exists_isBase
  rw [rank, ← hB.encard_eq_eRank, ← Set.ncard_def, ← sum_convexCopyCounts]
  exact hF.degree _ ((convexCopyMatroid_isBase_iff hF B).mp hB)

private theorem sum_convexCopyWeights {G : Type*} [AddCommMonoid G]
    (w : ι → G) (B : Finset (ι × Fin r)) :
    ∑ e ∈ B, w e.1 = ∑ i, convexCopyCounts (B : Set (ι × Fin r)) i • w i := by
  classical
  simp_rw [convexCopyCounts_coe, ← Finset.sum_const]
  exact (Finset.sum_fiberwise' B Prod.fst w).symm

/-- Giving each copy its coordinate's weight realizes exactly the group image of the support. -/
theorem convexCopyMatroid_basisSums {G : Type*} [AddCommGroup G]
    (hF : HomogeneousMConvex F r) (w : ι → G) :
    basisSums (convexCopyMatroid hF) (fun e => w e.1) = (fun a => ∑ i, a i • w i) '' F := by
  ext s
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨convexCopyCounts (B : Set (ι × Fin r)), (convexCopyMatroid_isBase_iff hF _).mp hB, ?_⟩
    exact (sum_convexCopyWeights w B).symm
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨B, hB, hcounts⟩ := exists_isBase_convexCopyCounts hF ha
    let s := (Set.toFinite B).toFinset
    have hs : (s : Set (ι × Fin r)) = B := Set.Finite.coe_toFinset _
    refine ⟨s, hs.symm ▸ hB, ?_⟩
    rw [sum_convexCopyWeights, hs, hcounts]

end SS3
