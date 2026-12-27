import Network.SourceCounts

namespace Network.Source
open Finset

variable {n b r m s : ℕ}

noncomputable def slotEquiv (w : Fin n → Fin 2) (i : Fin 2) :
    ↥(slots w i) ≃ Fin (slots w i).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

noncomputable def collect (k : ℕ) (a : ℝ) (w : Fin n → Fin 2) (i : Fin 2)
    (x : Block n) : Block k :=
  fun j => if h : j.val < (slots w i).card then x ((slotEquiv w i).symm ⟨j,h⟩) else a

theorem collect_mem {K : Set ℝ} {k : ℕ} {a : ℝ} (ha : a ∈ K)
    {w : Fin n → Fin 2} {i : Fin 2} {x : Block n} (hx : ∀ j, w j = i → x j ∈ K)
    (j : Fin k) : collect k a w i x j ∈ K := by
  unfold collect
  split
  · rename_i h
    exact hx _ (mem_filter.mp ((slotEquiv w i).symm ⟨j.val,h⟩).property).2
  · exact ha

theorem collect_dist (k : ℕ) (a : ℝ) (w : Fin n → Fin 2) (i : Fin 2) (x y : Block n) :
    dist (collect k a w i x) (collect k a w i y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  unfold collect
  split
  · exact dist_le_pi_dist _ _ _
  · simp

theorem collect_recover {k : ℕ} (a : ℝ) {w : Fin n → Fin 2} {i : Fin 2} (x y : Block n)
    (h : (slots w i).card ≤ k) (j : Fin n) (hj : w j = i) :
    dist (x j) (y j) ≤ dist (collect k a w i x) (collect k a w i y) := by
  let z : ↥(slots w i) := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let e := slotEquiv w i
  have hh := dist_le_pi_dist (collect k a w i x) (collect k a w i y) (Fin.castLE h (e z))
  simpa [collect,e,(e z).isLt,z] using hh

/-- One block of arbitrary binary flags can be identified by one separated
    real value. The length bound is fixed before the spatial limit. -/
theorem encode_mask {t : ℕ} (h : n ≤ t*m) :
    ∃ f : (Fin n → Fin 2) → Block m, (∀ x y, dist (f x) (f y) ≤ (2:ℝ)^t) ∧
      ∀ x y, x ≠ y → 1 ≤ dist (f x) (f y) := by
  obtain ⟨e⟩ : Nonempty ((Fin n → Fin 2) ↪ (Fin m → Fin (2^t))) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) h)
  let f := fun x j => ((e x j).val : ℝ)
  refine ⟨f,fun x y => ?_,fun x y hxy => ?_⟩
  · apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 2^t)).mpr
    intro j
    have hx : f x j ≤ (2:ℝ)^t := by unfold f; exact_mod_cast (e x j).isLt.le
    have hy : f y j ≤ (2:ℝ)^t := by unfold f; exact_mod_cast (e y j).isLt.le
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans hx,
      (sub_le_self _ (Nat.cast_nonneg _)).trans hy⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp (e.injective.ne hxy)
    apply le_trans _ (dist_le_pi_dist (f x) (f y) j)
    rw [Real.dist_eq]
    unfold f
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hj|hj
    · apply le_trans _ (neg_le_abs _)
      linarith [show ((e x j).val:ℝ) + 1 ≤ (e y j).val by exact_mod_cast hj]
    · apply le_trans _ (le_abs_self _)
      linarith [show ((e y j).val:ℝ) + 1 ≤ (e x j).val by exact_mod_cast hj]

abbrev Channels (s b r m : ℕ) := Fin b ⊕ ((Fin s × Fin r) ⊕ (Fin s × Fin m))

def packedWidth (s b r m : ℕ) := b + (s*r+s*m)

noncomputable def channelIndex : Channels s b r m ≃ Fin (packedWidth s b r m) :=
  Fintype.equivFinOfCardEq (by simp [Channels,packedWidth])

noncomputable def bundle (B : Block b) (R : Fin s → Block r) (M : Fin s → Block m) :
    Block (packedWidth s b r m) :=
  fun i => Sum.elim B (Sum.elim (Function.uncurry R) (Function.uncurry M)) (channelIndex.symm i)

theorem bundle_le {B B' : Block b} {R R' : Fin s → Block r} {M M' : Fin s → Block m}
    {D : ℝ} (hD : 0 ≤ D) :
    dist (bundle B R M) (bundle B' R' M') ≤ D ↔
      dist B B' ≤ D ∧ (∀ i, dist (R i) (R' i) ≤ D) ∧ (∀ i, dist (M i) (M' i) ≤ D) := by
  rw [dist_pi_le_iff hD,← (channelIndex (s := s) (b := b) (r := r) (m := m)).forall_congr_right]
  simp [bundle,Sum.forall,dist_pi_le_iff hD]

#print axioms Network.Source.collect_recover
#print axioms Network.Source.encode_mask
#print axioms Network.Source.bundle_le
end Network.Source
