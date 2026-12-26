import SS3.TypeIndicator
import SS3.TypeBasis
import SS3.MixedBase
import SS3.Force

/-! A basis outside the core can be taken from each realized type. If one of
its label rows also admits a different type, its chosen element occurs at
a label of rank at least two in the same row. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E] {M : Matroid E} {W : E → Set G}
variable {P Q L : AddSubgroup G} {x : G} {a : E}

theorem Realized.triple (hp : Realized M W L P) (hb : Bad M W) (hl : LeastLow M W L) :
    ∃ (a b c : E) (x y z : G), M.IsBase ({a,b,c} : Set E) ∧
      x ∈ W a ∧ y ∈ W b ∧ z ∈ W c ∧ InType W L P a ∧ InType W L P b ∧ InType W L P c ∧
      x+y+z ∉ core L (sums M W) := by
  classical
  obtain ⟨J,⟨e,he,rfl⟩,hn,hle⟩ := hp.2
  obtain ⟨B,hB,heB,f,hf,ho⟩ := saturation_realization_basis M W hb.sat e he L hn
  have hs : (∑ i ∈ B, f i) ∈ sums M W \ core L (sums M W) :=
    ⟨⟨B,hB,f,hf,rfl⟩,ho⟩
  have ht := type_basis_of_partial_sum hb hl hp.1 hle hs hB heB hf rfl
  have hc := congrArg ENat.toNat hB.encard_eq_eRank
  rw [encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at hc
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp (hc.trans hb.rank_eq)
  refine ⟨a,b,c,f a,f b,f c,by simpa using hB,hf a (by simp), hf b (by simp),
    hf c (by simp),ht a (by simp),ht b (by simp),ht c (by simp),?_⟩
  rwa [Finset.sum_insert (by simp [hab,hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, ← add_assoc] at ho

theorem InType.cross (ha : InType W L P a) (hb : Bad M W) (hl : LeastLow M W L)
    (hp : Realized M W L P) (ha' : M.IsNonloop a) (hx : x ∈ W a)
    (hn : ¬ Pure M W L P x) :
    ∃ t ∈ orbit L x, t ∈ W a ∧ 2 ≤ profile M W t := by
  unfold Pure at hn
  push Not at hn
  obtain ⟨y,hy,u,hu,hyu,hun⟩ := hn
  have hneq : periods (W u) ≠ periods (W a) := by
    intro h
    apply hun
    unfold InType
    rw [h]
    exact ha
  obtain ⟨hne,hi⟩ := ne_and_indep_pair_of_periods_ne hb.sat hu ha' hneq
  have hle : L ≤ P ⊔ periods (W u) := by
    by_cases h : L ≤ periods (W u)
    · exact h.trans le_sup_right
    exact hl.le_join hb hp.1 ⟨u,hu,rfl⟩ (fun h' => hun ⟨h',h⟩)
  obtain ⟨p,hp',j,hj,hadd⟩ := AddSubgroup.mem_sup.mp (hle (mem_orbit.mp hy))
  have heq : x+p = y + -j := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq,add_assoc,hadd,add_comm,sub_add_cancel]
  have hxa := (mem_periods.mp (ha.1 hp') x).mpr hx
  have hxu : x+p ∈ W u := by
    rw [heq]
    exact (mem_periods.mp ((periods (W u)).neg_mem hj) y).mpr hyu
  refine ⟨x+p,mem_orbit.mpr ?_,hxa,?_⟩
  · rw [add_sub_cancel_left]
    exact hp.1.le_low hb hl.1 hp'
  · have hs : ({u,a} : Set E) ⊆ fibre W (x+p) := pair_subset hxu hxa
    have h := ENat.toNat_le_toNat (hi.encard_le_eRk_of_subset hs)
      (M.isRkFinite_set _).eRk_lt_top.ne
    simpa only [encard_pair hne, ENat.toNat_ofNat, profile, rk] using h

end SS3
