import SS3.Finish
import Mathlib.GroupTheory.Index

open Set Journal.Weights
open scoped BigOperators

namespace SS3

variable {E G Q T : Type*} [Finite E]
variable [AddCommGroup G] [AddCommGroup Q] [AddCommGroup T]

private theorem coverage_rk_mono {M : Matroid E} {X Y : Set E} (h : X ⊆ Y) :
    rk M X ≤ rk M Y :=
  ENat.toNat_le_toNat (M.eRk_mono h) (M.isRkFinite_set Y).eRk_lt_top.ne

private theorem coverage_rk_union_le (M : Matroid E) (X Y : Set E) :
    rk M (X ∪ Y) ≤ rk M X + rk M Y := by
  have hx := (M.isRkFinite_set X).eRk_lt_top
  have hy := (M.isRkFinite_set Y).eRk_lt_top
  simpa only [rk, ENat.toNat_add hx.ne hy.ne] using
    ENat.toNat_le_toNat (M.eRk_union_le_eRk_add_eRk X Y) (ENat.add_lt_top.mpr ⟨hx, hy⟩).ne

private theorem coverage_rk_biUnion_le {ι : Type*} (M : Matroid E)
    (s : Finset ι) (A : ι → Set E) :
    rk M (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, rk M (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rk]
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (coverage_rk_union_le M (A i) _).trans (Nat.add_le_add_left ih _)

omit [Finite E] in
private theorem coverage_project_comp (W : E → Set G) (q : G →+ Q) (r : Q →+ T) :
    project r (project q W) = project (r.comp q) W := by
  funext e
  exact Set.image_image r q (W e)

variable [Finite G]

omit [AddCommGroup G] [AddCommGroup Q] in
/-- Refining the labels can only increase their total fibre rank. The map on
labels may be any function, and the coarse labels may cover only part of its image. -/
theorem mass_le_of_fibre_refinement (M : Matroid E) {V : E → Set G} {W : E → Set Q}
    (f : G → Q) (h : ∀ e, W e ⊆ f '' V e) : mass M W ≤ mass M V := by
  classical
  let := Fintype.ofFinite G
  let labels : Finset Q := Finset.univ.image f
  have hs : Function.support (fun t => rk M (fibre W t)) ⊆ (labels : Set Q) := by
    intro t ht
    by_contra hnot
    have hempty : fibre W t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨g, _, rfl⟩ := h e he
      exact hnot (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
    exact ht (by simp [hempty, rk])
  have hfibre (t : Q) :
      fibre W t ⊆ ⋃ g ∈ Finset.univ.filter (fun g => f g = t), fibre V g := by
    intro e he
    obtain ⟨g, hg, hgt⟩ := h e he
    exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hg⟩
  unfold mass
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_fintype]
  calc
    (∑ t ∈ labels, rk M (fibre W t)) ≤
        ∑ t ∈ labels, ∑ g ∈ Finset.univ.filter (fun g => f g = t), rk M (fibre V g) :=
      Finset.sum_le_sum fun t _ =>
        (coverage_rk_mono (hfibre t)).trans (coverage_rk_biUnion_le M _ _)
    _ = ∑ g : G, rk M (fibre V g) :=
      Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem f hg) _

theorem mass_map_le (M : Matroid E) (W : E → Set G) (q : G →+ Q) :
    mass M (project q W) ≤ mass M W :=
  mass_le_of_fibre_refinement M q (fun _ => Subset.rfl)

theorem mass_project_le (M : Matroid E) (W : E → Set G) {L K : AddSubgroup G} (h : L ≤ K) :
    mass M (project (QuotientAddGroup.mk' K) W) ≤
      mass M (project (QuotientAddGroup.mk' L) W) := by
  let q : (G ⧸ L) →+ (G ⧸ K) :=
    QuotientAddGroup.map L K (AddMonoidHom.id G) (by simpa using h)
  have hcomp : q.comp (QuotientAddGroup.mk' L) = QuotientAddGroup.mk' K := by
    ext g
    rfl
  have hmass := mass_map_le M (project (QuotientAddGroup.mk' L) W) q
  rwa [coverage_project_comp, hcomp] at hmass

omit [AddCommGroup G] [AddCommGroup Q] in
/-- A finer system of labels retains any threshold already met by its coarsening. -/
theorem coverage_threshold_of_refinement (M : Matroid E) {V : E → Set G} {W : E → Set Q}
    (f : G → Q) (h : ∀ e, W e ⊆ f '' V e) {n : ℕ}
    (hc : rank M + n ≤ 1 + mass M W) : rank M + n ≤ 1 + mass M V :=
  hc.trans (Nat.add_le_add_left (mass_le_of_fibre_refinement M f h) 1)

theorem coverage_threshold_of_subgroup_le (M : Matroid E) (W : E → Set G)
    {L K : AddSubgroup G} (h : L ≤ K)
    (hc : rank M + K.index ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)) :
    rank M + K.index ≤ 1 + mass M (project (QuotientAddGroup.mk' L) W) :=
  hc.trans (Nat.add_le_add_left (mass_project_le M W h) 1)

private theorem coverage_mass_project_equiv (M : Matroid E) (W : E → Set G) (e : G ≃+ Q) :
    mass M (project e.toAddMonoidHom W) = mass M W := by
  have : Finite Q := Finite.of_injective e.symm e.symm.injective
  have h := mass_map_le M (project e.toAddMonoidHom W) e.symm.toAddMonoidHom
  have he : project e.symm.toAddMonoidHom (project e.toAddMonoidHom W) = W := by
    funext x
    simp [project, Set.image_image]
  rw [he] at h
  exact (mass_map_le M W e.toAddMonoidHom).antisymm h

/-- A quotient of a surjective image has the same fibre ranks as the quotient
of the original group by the pulled-back subgroup. -/
theorem mass_project_comap (M : Matroid E) (W : E → Set G)
    (q : G →+ Q) (hq : Function.Surjective q) (K : AddSubgroup Q) :
    mass M (project (QuotientAddGroup.mk' K) (project q W)) =
      mass M (project (QuotientAddGroup.mk' (K.comap q)) W) := by
  let f := (QuotientAddGroup.mk' K).comp q
  have hf : Function.Surjective f := (QuotientAddGroup.mk'_surjective K).comp hq
  have hker : f.ker = K.comap q := by
    rw [← AddMonoidHom.comap_ker, QuotientAddGroup.ker_mk']
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  have he : e.toAddMonoidHom.comp (QuotientAddGroup.mk' f.ker) = f := by
    ext g
    rfl
  rw [coverage_project_comp, ← show e.toAddMonoidHom.comp (QuotientAddGroup.mk' f.ker) =
      (QuotientAddGroup.mk' K).comp q from he, ← coverage_project_comp,
    coverage_mass_project_equiv]
  exact congrArg (fun H : AddSubgroup G => mass M (project (QuotientAddGroup.mk' H) W)) hker

/-- The coverage threshold holds on the quotient by each proper subgroup. -/
def QuotientCoverage (M : Matroid E) (W : E → Set G) : Prop :=
  ∀ K : AddSubgroup G, K ≠ ⊤ →
    rank M + K.index ≤ 1 + mass M (project (QuotientAddGroup.mk' K) W)

theorem QuotientCoverage.project {M : Matroid E} {W : E → Set G}
    (h : QuotientCoverage M W) (q : G →+ Q) (hq : Function.Surjective q) :
    QuotientCoverage M (project q W) := by
  intro K hK
  have hproper : K.comap q ≠ ⊤ := by
    intro heq
    apply hK
    apply AddSubgroup.comap_injective hq
    simpa using heq
  rw [mass_project_comap M W q hq K, ← K.index_comap_of_surjective hq]
  exact h (K.comap q) hproper

/-- The rank excess of the fibres over the quotient by `K`. -/
noncomputable def quotientDeficit (M : Matroid E) (W : E → Set G) (K : AddSubgroup G) : ℕ :=
  mass M (project (QuotientAddGroup.mk' K) W) - rank M

theorem quotientDeficit_antitone (M : Matroid E) (W : E → Set G) :
    Antitone (quotientDeficit M W) :=
  fun _ _ h => Nat.sub_le_sub_right (mass_project_le M W h) _

omit [AddCommGroup G] in
private theorem coverage_rank_le_mass {M : Matroid E} {W : E → Set G}
    (hv : Valid W) : rank M ≤ mass M W := by
  let := Fintype.ofFinite G
  have hsub : M.E ⊆ ⋃ g ∈ (Finset.univ : Finset G), fibre W g := by
    intro e _
    obtain ⟨g, hg⟩ := hv e
    exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_univ _, hg⟩
  have h := coverage_rk_mono (M := M) hsub
  rw [show rk M M.E = rank M from congrArg ENat.toNat M.eRk_ground] at h
  exact h.trans (by
    rw [mass, finsum_eq_sum_of_fintype]
    exact coverage_rk_biUnion_le M Finset.univ _)

theorem quotientCoverage_iff_deficit {M : Matroid E} {W : E → Set G} (hv : Valid W) :
    QuotientCoverage M W ↔ ∀ K : AddSubgroup G, K ≠ ⊤ →
      K.index ≤ 1 + quotientDeficit M W K := by
  constructor <;> intro h K hK <;>
    have hr := coverage_rank_le_mass (M := M) (hv.project (QuotientAddGroup.mk' K)) <;>
    have hk := h K hK <;> unfold quotientDeficit at * <;> omega

omit [Finite E] [Finite G] in
/-- An upper bound below the threshold certifies failure of the threshold
at this subgroup without computing the exact excess. -/
theorem coverage_threshold_fails_of_deficit_upper_bound
    {M : Matroid E} {W : E → Set G} {K : AddSubgroup G} {u : ℕ}
    (hu : quotientDeficit M W K ≤ u) (hsmall : 1 + u < K.index) :
    1 + quotientDeficit M W K < K.index :=
  (Nat.add_le_add_left hu 1).trans_lt hsmall

/-- First screen subgroups using upper bounds on their excesses. Any
rejected proper subgroup disproves the universal threshold. The other
subgroups still require the exact inequality. -/
theorem quotientCoverage_iff_screen {M : Matroid E} {W : E → Set G} (hv : Valid W)
    (u : AddSubgroup G → ℕ) (hu : ∀ K, quotientDeficit M W K ≤ u K) :
    QuotientCoverage M W ↔
      (∀ K : AddSubgroup G, K ≠ ⊤ → K.index ≤ 1 + u K) ∧
      (∀ K : AddSubgroup G, K ≠ ⊤ → K.index ≤ 1 + u K →
        K.index ≤ 1 + quotientDeficit M W K) := by
  rw [quotientCoverage_iff_deficit hv]
  constructor
  · intro h
    exact ⟨fun K hK => (h K hK).trans (Nat.add_le_add_left (hu K) 1),
      fun K hK _ => h K hK⟩
  · rintro ⟨hpass, hcheck⟩ K hK
    exact hcheck K hK (hpass K hK)

/-- The period-corrected bound turns the quotient thresholds into full coverage. -/
theorem sums_eq_univ_of_quotientCoverage {M : Matroid E} {W : E → Set G}
    (hv : Valid W) (hb : Bound M W) (hc : QuotientCoverage M W) : sums M W = univ := by
  let H := periods (sums M W)
  by_cases htop : H = ⊤
  · obtain ⟨s, hs⟩ := sums_nonempty M W hv
    apply Set.eq_univ_of_forall
    intro g
    have hd : g - s ∈ H := by rw [htop]; exact AddSubgroup.mem_top _
    simpa only [add_sub_cancel] using (mem_periods.mp hd s).mpr hs
  · have hm := Nat.mul_le_mul_left (Nat.card H) (hc H htop)
    rw [H.index_eq_card, Nat.mul_add] at hm
    have hcard : Nat.card G ≤ (sums M W).ncard := by
      rw [H.card_eq_card_quotient_mul_card_addSubgroup,
        Nat.mul_comm (Nat.card (G ⧸ H)) (Nat.card H)]
      exact Nat.le_of_add_le_add_left ((hm.trans hb).trans_eq (Nat.add_comm _ _))
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simpa using hcard)

theorem sums_eq_univ_of_quotientCoverage_rank_le_three {M : Matroid E} {W : E → Set G}
    (hv : Valid W) (hr : rank M ≤ 3) (hc : QuotientCoverage M W) : sums M W = univ :=
  sums_eq_univ_of_quotientCoverage hv (schrijverSeymour_rank_le_three M W hr) hc

end SS3
