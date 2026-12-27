import Affine.BandBoolean
open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma wt_axis (i : ι) : wt (axis i) = 1 := by
  have he : sites (axis i) = {i} := by ext j; simp [axis,Pi.single_apply]
  simp [wt,he]

/-- A first difference within each fibre, retaining the first coordinate itself. -/
def chain (prev : ι → ι) : Cube ι →ₗ[Bit] Cube ι where
  toFun x i := if prev i = i then x i else x i + x (prev i)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split <;> abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp [mul_add]

lemma chains (B : ι → κ) : ∃ T : Change ι,
    (∀ i, wt (T (axis i)) ≤ 2) ∧ (∀ a, wt (T (blocks B a)) ≤ Fintype.card κ) := by
  let e := Fintype.equivFin ι
  have step (i : ι) : ∃ j, B j = B i ∧ e j ≤ e i ∧
      (∀ t, B t = B i → e t < e i → j ≠ i ∧ e t ≤ e j) := by
    let S := univ.filter (fun t => B t = B i ∧ e t < e i)
    by_cases h : S.Nonempty
    · obtain ⟨j,hj,hm⟩ := exists_max_image S e h
      obtain ⟨hb,he⟩ := (mem_filter.mp hj).2
      exact ⟨j,hb,he.le,fun t ht ht' => ⟨ne_of_apply_ne _ he.ne,
        hm t (mem_filter.mpr ⟨mem_univ _,ht,ht'⟩)⟩⟩
    exact ⟨i,rfl,le_rfl,fun t ht ht' =>
      (h ⟨t,mem_filter.mpr ⟨mem_univ _,ht,ht'⟩⟩).elim⟩
  choose p hb he hm using step
  have hi : Function.Injective (chain p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨j,hj,hmin⟩ := exists_min_image (sites x) e ⟨i,mem_sites.mpr hi⟩
    have ht := congrFun hx j
    simp only [chain,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at ht
    apply mem_sites.mp hj
    split at ht
    · exact ht
    · rename_i h
      have h0 : x (p j) = 0 := by
        by_contra hc
        exact h (e.injective (le_antisymm (he j) (hmin _ (mem_sites.mpr hc))))
      simpa [h0] using ht
  let T := LinearEquiv.ofBijective (chain p) (Finite.injective_iff_bijective.mp hi)
  refine ⟨T,fun i => ?_,fun a => ?_⟩
  · let S := univ.filter fun j => p j = i ∧ j ≠ i
    have hn (j l : ι) (hj : j ∈ S) (hl : l ∈ S) (h : e j < e l) : False := by
      obtain ⟨hj',hne⟩ := (mem_filter.mp hj).2
      obtain ⟨hl',_⟩ := (mem_filter.mp hl).2
      have hh := (hm l j (by rw [← hb j,← hb l,hj',hl']) h).2
      rw [hl',← hj'] at hh
      exact hne ((e.injective (le_antisymm hh (he j))).trans hj')
    have hS : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj l hl
      exact e.injective (le_antisymm (le_of_not_gt (hn l j hl hj)) (le_of_not_gt (hn j l hj hl)))
    have hsub : sites (T (axis i)) ⊆ insert i S := by
      intro j hj
      by_cases h : j=i
      · simp [h]
      by_cases h' : p j=i
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h',h⟩)
      have h0 : chain p (axis i) j = 0 := by simp [chain,h,h']
      exact (mem_sites.mp hj h0).elim
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  · have hs (i : ι) (h : i ∈ sites (T (blocks B a))) : p i = i := by
      by_contra hn
      apply mem_sites.mp h
      change chain p (blocks B a) i = 0
      simp [chain,blocks,hn,hb]
    apply le_trans _ (card_le_univ (univ : Finset κ))
    apply card_le_card_of_injOn B (fun _ _ => mem_univ _)
    intro i hi j hj hij
    exact e.injective (le_antisymm
      (le_of_not_gt (fun ht => (hm i j hij.symm ht).1 (hs i hi)))
      (le_of_not_gt (fun ht => (hm j i hij ht).1 (hs j hj))))

lemma chain_low (T : Change ι) (hT : ∀ i, wt (T (axis i)) ≤ 2) (x : Cube ι) :
    wt (T x) ≤ 2*wt x := by
  calc
    _ = wt (∑ i ∈ sites x, T (axis i)) := by rw [← map_sum,sum_axes]
    _ ≤ ∑ i ∈ sites x, wt (T (axis i)) := wt_sum _ _
    _ ≤ ∑ _i ∈ sites x, 2 := sum_le_sum fun i _ => hT i
    _ = _ := by simp [wt,mul_comm]

theorem real_upper {k : ℕ} {B : ι → κ} {f : Cube ι → ℝ} (hb : InBands (blocks B) k f) :
    ∃ A : Matrix ι ι Bit, A.det ≠ 0 ∧ DegreeLE (f ∘ affine A 0) (2*k+Fintype.card κ) := by
  obtain ⟨T,hs,hp⟩ := chains B
  have he (u : Cube ι) (hu : ft f u ≠ 0) :
      wt (T u) ≤ 2*k+Fintype.card κ ∧ sites (T u) ⊆ univ := by
    obtain ⟨a,ha⟩ := hb u hu
    refine ⟨?_,subset_univ _⟩
    have h := (wt_add _ _).trans (Nat.add_le_add
      ((chain_low T hs _).trans (Nat.mul_le_mul_left _ ha)) (hp a))
    rwa [← map_add,cancel_pair] at h
  obtain ⟨A,hA,hd,_⟩ := compress T he
  exact ⟨A,hA,hd⟩

theorem ends_real_upper {k : ℕ} {f : Cube ι → ℝ} (hb : ends k f) :
    ∃ A : Matrix ι ι Bit, A.det ≠ 0 ∧ DegreeLE (f ∘ affine A 0) (2*k+1) := by
  simpa using real_upper ((ends_iff _ _).mp hb)

#print axioms real_upper
#print axioms ends_real_upper

end
end Affine.Band
