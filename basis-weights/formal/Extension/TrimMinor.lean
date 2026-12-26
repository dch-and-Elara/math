import Extension.TrimRestriction
import Apps.Dual

open Set Matroid Journal.Weights

namespace SS3

variable {E C G : Type*}

private theorem rk_colourClass (M : Matroid E) (c : E → C) (i : C) :
    rk M (fibre (fun e => {c e}) i) = rk M (colourClass M c i) := by
  rw [rk, rk, ← M.eRk_inter_ground (fibre _ _)]
  have h : fibre (fun e => {c e}) i ∩ M.E = colourClass M c i := by
    ext e
    simp [colourClass, fibre, eq_comm, and_comm]
  rw [h]

private theorem mass_eq_sum_colourClasses (M : Matroid E) (c : E → C) (s : Finset C)
    (hs : ∀ e ∈ M.E, c e ∈ s) :
    mass M (fun e => {c e}) = ∑ i ∈ s, rk M (colourClass M c i) := by
  rw [mass]
  simp_rw [rk_colourClass M c]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra his
  have he : colourClass M c i = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro e ⟨he, hei⟩
    exact his (hei ▸ hs e he)
  exact hi (by simp [he, rk])

private theorem sum_ncard_colourClasses (M : Matroid E) [M.Finite]
    (c : E → C) (s : Finset C) (hs : ∀ e ∈ M.E, c e ∈ s) :
    (∑ i ∈ s, (colourClass M c i).ncard) = M.E.ncard := by
  classical
  let ground := M.ground_finite.toFinset
  have h (i : C) : colourClass M c i = ((ground.filter fun e => c e = i) : Set E) := by
    ext e
    simp [colourClass, ground]
  simp_rw [h, Set.ncard_coe_finset]
  rw [← Finset.card_eq_sum_card_fiberwise (fun e he => hs e (by simpa [ground] using he)),
    ← Set.ncard_coe_finset]
  simp [ground]

private theorem mass_eq_ground_of_indep (M : Matroid E) [M.Finite] (c : E → C)
    (hi : ∀ i, M.Indep (colourClass M c i)) :
    mass M (fun e => {c e}) = M.E.ncard := by
  classical
  let s := M.ground_finite.toFinset.image c
  have hs (e : E) (he : e ∈ M.E) : c e ∈ s :=
    Finset.mem_image_of_mem c (by simpa using he)
  rw [mass_eq_sum_colourClasses M c s hs, ← sum_ncard_colourClasses M c s hs]
  exact Finset.sum_congr rfl fun i _ => congrArg ENat.toNat (hi i).eRk_eq_encard

private theorem rank_add_corank (M : Matroid E) [M.Finite] :
    rank M + rank M✶ = M.E.ncard := by
  have hM := (M.eRank_ne_top_iff).2 (inferInstance : M.RankFinite)
  have hD := (M✶.eRank_ne_top_iff).2 (inferInstance : M✶.RankFinite)
  simpa only [rank, ENat.toNat_add hM hD, ← Set.ncard_def] using
    congrArg ENat.toNat M.eRank_add_eRank_dual

theorem colourTrim_ground_ncard (M : Matroid E) [M.Finite] (c : E → C) :
    (colourTrim M c).E.ncard = mass M (fun e => {c e}) := by
  rw [← colourTrim_mass]
  exact (mass_eq_ground_of_indep _ _ (colourTrim_indep M c)).symm

theorem colourTrim_corank (M : Matroid E) [M.Finite] (c : E → C) :
    rank (colourTrim M c)✶ = mass M (fun e => {c e}) - rank M := by
  have h := rank_add_corank (colourTrim M c)
  rw [colourTrim_rank, colourTrim_ground_ncard] at h
  omega

/-- The minimum number of elements of colour `i` in a basis, expressed
as the rank loss when its colour class is deleted. -/
noncomputable def colourLoss (M : Matroid E) (c : E → C) (i : C) : ℕ :=
  rank M - rk M (M.E \ colourClass M c i)

theorem colourTrim_colourLoss (M : Matroid E) (c : E → C) (i : C) :
    colourLoss (colourTrim M c) c i = colourLoss M c i := by
  have hc (N : Matroid E) : N.E \ colourClass N c i = (c ⁻¹' ({i} : Set C)ᶜ) ∩ N.E := by
    ext e
    change (e ∈ N.E ∧ ¬ (e ∈ N.E ∧ c e = i)) ↔ (¬ c e = i ∧ e ∈ N.E)
    tauto
  simp only [colourLoss, colourTrim_rank, rk, hc, Matroid.eRk_inter_ground,
    colourTrim_eRk_preimage]

private theorem dual_rk_add_colourLoss (M : Matroid E) [M.Finite] (c : E → C) (i : C) :
    rk M✶ (colourClass M✶ c i) + colourLoss M c i = (colourClass M c i).ncard := by
  let X := colourClass M c i
  have hX : X ⊆ M.E := fun _ he => he.1
  have ht : ∀ (N : Matroid E) [N.RankFinite] (Y : Set E), N.eRk Y ≠ ⊤ :=
    fun N _ Y => N.eRk_ne_top_iff.mpr (N.isRkFinite_set Y)
  have h := congrArg ENat.toNat (M.eRk_dual_add_eRank X hX)
  rw [ENat.toNat_add (ht M✶ X) ((M.eRank_ne_top_iff).2 inferInstance),
    ENat.toNat_add (ht M (M.E \ X)) ((M.ground_finite.subset hX).encard_lt_top.ne)] at h
  change rk M✶ X + rank M = rk M (M.E \ X) + X.ncard at h
  have hl : rk M (M.E \ X) ≤ rank M :=
    ENat.toNat_le_toNat (M.eRk_le_eRank _) ((M.eRank_ne_top_iff).2 inferInstance)
  change rk M✶ X + (rank M - rk M (M.E \ X)) = X.ncard
  omega

private theorem dual_indep_colourClass_iff (M : Matroid E) [M.Finite] (c : E → C) (i : C) :
    M✶.Indep (colourClass M✶ c i) ↔ colourLoss M c i = 0 := by
  let X := colourClass M c i
  have hX : X.Finite := M.ground_finite.subset (fun _ he => he.1)
  have hr := dual_rk_add_colourLoss M c i
  change rk M✶ X + colourLoss M c i = X.ncard at hr
  change M✶.Indep X ↔ _
  rw [M✶.indep_iff_eRk_eq_encard_of_finite hX]
  constructor
  · intro h
    have h' : rk M✶ X = X.ncard := congrArg ENat.toNat h
    omega
  · intro h
    have h' : rk M✶ X = X.ncard := by omega
    have hR : M✶.eRk X ≠ ⊤ := M✶.eRk_ne_top_iff.mpr (M✶.isRkFinite_set X)
    exact (ENat.natCast_toNat_eq_self.mpr hR).symm.trans
      ((congrArg (fun n : ℕ => (n : ℕ∞)) h').trans
        (ENat.natCast_toNat_eq_self.mpr hX.encard_lt_top.ne))

private theorem dual_mass_add_sum_colourLoss (M : Matroid E) [M.Finite]
    (c : E → C) (s : Finset C) (hs : ∀ e ∈ M.E, c e ∈ s) :
    mass M✶ (fun e => {c e}) + (∑ i ∈ s, colourLoss M c i) = M.E.ncard := by
  rw [mass_eq_sum_colourClasses M✶ c s hs, ← Finset.sum_add_distrib,
    ← sum_ncard_colourClasses M c s hs]
  exact Finset.sum_congr rfl fun i _ => dual_rk_add_colourLoss M c i

theorem colourTrim_dual_excess (M : Matroid E) [M.Finite] (c : E → C) :
    mass (colourTrim M c)✶ (fun e => {c e}) - rank (colourTrim M c)✶ =
      mass M✶ (fun e => {c e}) - rank M✶ := by
  classical
  let s := M.ground_finite.toFinset.image c
  have hs (e : E) (he : e ∈ M.E) : c e ∈ s :=
    Finset.mem_image_of_mem c (by simpa using he)
  have hM := dual_mass_add_sum_colourLoss M c s hs
  have hT := dual_mass_add_sum_colourLoss (colourTrim M c) c s
    (fun e he => hs e (colourTrim_ground_subset M c he))
  have hrM := rank_add_corank M
  have hrT := rank_add_corank (colourTrim M c)
  simp only [colourTrim_colourLoss] at hT
  rw [colourTrim_rank] at hrT
  omega

/-- Trim the colour classes, trim the dual colour classes, and dualize back. -/
noncomputable def colourTrimMinor (M : Matroid E) (c : E → C) : Matroid E :=
  (colourTrim (colourTrim M c)✶ c)✶

instance colourTrimMinor_finite (M : Matroid E) [M.Finite] (c : E → C) :
    (colourTrimMinor M c).Finite := by
  unfold colourTrimMinor
  infer_instance

/-- This construction is a deletion followed by a contraction. -/
theorem colourTrimMinor_eq_delete_contract (M : Matroid E) (c : E → C) :
    colourTrimMinor M c =
      (M ＼ (M.E \ (colourTrim M c).E)) ／ ((colourTrim M c).E \ (colourTrimMinor M c).E) := by
  unfold colourTrimMinor
  conv_lhs => rw [colourTrim_eq_delete (colourTrim M c)✶ c, Matroid.dual_delete_dual]
  rw [Matroid.dual_ground, Matroid.dual_ground, ← colourTrim_eq_delete M c]

theorem colourTrimMinor_rank_corank (M : Matroid E) [M.Finite] (c : E → C) :
    rank (colourTrimMinor M c) = mass M✶ (fun e => {c e}) - rank M✶ ∧
    rank (colourTrimMinor M c)✶ = mass M (fun e => {c e}) - rank M := by
  constructor
  · unfold colourTrimMinor
    rw [colourTrim_corank, colourTrim_dual_excess]
  · unfold colourTrimMinor
    rw [Matroid.dual_dual, colourTrim_rank, colourTrim_corank]

theorem colourTrimMinor_ncard (M : Matroid E) [M.Finite] (c : E → C) :
    (colourTrimMinor M c).E.ncard =
      (mass M (fun e => {c e}) - rank M) + (mass M✶ (fun e => {c e}) - rank M✶) := by
  rw [← rank_add_corank, (colourTrimMinor_rank_corank M c).1, (colourTrimMinor_rank_corank M c).2,
    Nat.add_comm]

theorem colourTrimMinor_indep (M : Matroid E) [M.Finite] (c : E → C) (i : C) :
    (colourTrimMinor M c).Indep (colourClass (colourTrimMinor M c) c i) := by
  unfold colourTrimMinor
  rw [dual_indep_colourClass_iff, colourTrim_colourLoss, ← dual_indep_colourClass_iff,
    Matroid.dual_dual]
  exact colourTrim_indep M c i

theorem colourTrimMinor_dual_indep (M : Matroid E) (c : E → C) (i : C) :
    (colourTrimMinor M c)✶.Indep (colourClass (colourTrimMinor M c)✶ c i) := by
  unfold colourTrimMinor
  rw [Matroid.dual_dual]
  exact colourTrim_indep (colourTrim M c)✶ c i

theorem colourTrimMinor_masses (M : Matroid E) [M.Finite] (c : E → C) :
    mass (colourTrimMinor M c) (fun e => {c e}) = (colourTrimMinor M c).E.ncard ∧
    mass (colourTrimMinor M c)✶ (fun e => {c e}) = (colourTrimMinor M c).E.ncard := by
  exact ⟨mass_eq_ground_of_indep _ _ (colourTrimMinor_indep M c),
    (mass_eq_ground_of_indep _ _ (colourTrimMinor_dual_indep M c)).trans
      (congrArg Set.ncard Matroid.dual_ground)⟩

variable [Finite E] [AddCommGroup G]

/-- The second trim shifts the sumset by the net change of total ground
weight between the two restrictions. The identity also applies to group-valued
colour profiles by choosing the relabeling accordingly. -/
theorem basisSums_colourTrimMinor_comp (M : Matroid E) (c : E → C) (f : C → G) :
    ∃ t : G, basisSums (colourTrimMinor M c) (f ∘ c) =
      (fun s => t + s) '' basisSums M (f ∘ c) := by
  classical
  let N := colourTrim M c
  let P := colourTrim N✶ c
  let w := f ∘ c
  let a := ∑ e ∈ (Set.toFinite N.E).toFinset, w e
  let b := ∑ e ∈ (Set.toFinite P.E).toFinset, w e
  refine ⟨b - a, ?_⟩
  change basisSums P✶ w = _
  rw [basisSums_dual_eq_image P w, basisSums_colourTrim_comp N✶ c f,
    basisSums_dual_eq_image N w, basisSums_colourTrim_comp M c f, Set.image_image]
  change (fun s => b - (a - s)) '' basisSums M w = _
  simp only [sub_sub_eq_add_sub, add_sub_right_comm, w]

theorem basisSums_colourTrimMinor_card (M : Matroid E) (w : E → G) :
    (basisSums (colourTrimMinor M w) w).ncard = (basisSums M w).ncard := by
  unfold colourTrimMinor
  rw [basisSums_dual_card, basisSums_colourTrim, basisSums_dual_card, basisSums_colourTrim]

theorem basisSums_colourTrimMinor_periods (M : Matroid E) (w : E → G) :
    periods (basisSums (colourTrimMinor M w) w) = periods (basisSums M w) := by
  unfold colourTrimMinor
  rw [basisSums_dual_periods, basisSums_colourTrim, basisSums_dual_periods, basisSums_colourTrim]


/-- The vector of colour counts records all coordinates simultaneously. -/
noncomputable def countUnit (i : C) : C → ℤ := by
  classical
  exact fun j => if i = j then 1 else 0

private theorem countUnit_total (M : Matroid E) (c : E → C) (i : C) :
    (∑ e ∈ (Set.toFinite M.E).toFinset, countUnit (c e)) i = (colourClass M c i).ncard := by
  classical
  let g := (Set.toFinite M.E).toFinset
  have h : colourClass M c i = (↑(g.filter fun e => c e = i) : Set E) := by
    ext e
    simp [colourClass,g]
  rw [h, ncard_coe_finset, Finset.sum_apply]
  simp [countUnit,g]

omit [Finite E] in
private theorem trim_size (M : Matroid E) (c : E → C) (i : C) :
    (colourClass (colourTrim M c) c i).ncard = rk M (colourClass M c i) := by
  have h (N : Matroid E) : colourClass N c i = (c ⁻¹' {i}) ∩ N.E := by
    ext e
    simp [colourClass,and_comm]
  have he : rk (colourTrim M c) (colourClass (colourTrim M c) c i) =
      (colourClass (colourTrim M c) c i).ncard :=
    congrArg ENat.toNat (colourTrim_indep M c i).eRk_eq_encard
  rw [← he,h,h,rk,rk,Matroid.eRk_inter_ground,Matroid.eRk_inter_ground,colourTrim_eRk_preimage]

/-- The exact translation of the entire set of count vectors is minus the
coordinatewise mandatory multiplicity, with no choice of translation left. -/
theorem colourTrimMinor_count_vectors (M : Matroid E) (c : E → C) :
    basisSums (colourTrimMinor M c) (countUnit ∘ c) =
      (fun x : C → ℤ => x - fun i => (colourLoss M c i : ℤ)) '' basisSums M (countUnit ∘ c) := by
  classical
  let N := colourTrim M c
  let P := colourTrim N✶ c
  let w := countUnit ∘ c
  let a := ∑ e ∈ (Set.toFinite N.E).toFinset, w e
  let b := ∑ e ∈ (Set.toFinite P.E).toFinset, w e
  have hd (i : C) : b i + (colourLoss M c i : ℤ) = a i := by
    dsimp only [a,b,w,Function.comp_apply]
    rw [countUnit_total, countUnit_total, trim_size N✶, ← colourTrim_colourLoss M c i]
    exact_mod_cast dual_rk_add_colourLoss N c i
  change basisSums P✶ (countUnit ∘ c) = _
  rw [basisSums_dual_eq_image P, basisSums_colourTrim_comp N✶ c countUnit,
    basisSums_dual_eq_image N, basisSums_colourTrim_comp M c countUnit, Set.image_image]
  change (fun s => b - (a - s)) '' basisSums M (countUnit ∘ c) = _
  apply congrArg (fun f : (C → ℤ) → (C → ℤ) => f '' basisSums M (countUnit ∘ c))
  funext x i
  simp only [Pi.sub_apply]
  have := hd i
  omega

end SS3
