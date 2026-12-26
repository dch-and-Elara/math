import Extension.Survival
import Extension.Blocks

/-! Deletion losses in the two one-label colour statistics. -/

open Set
open scoped Matroid

namespace SS3

variable {E G : Type*} {M : Matroid E}

private theorem rk_le_rk_restrict_add_deleted [M.Finite] (X Z : Set E) :
    rk M X ≤ rk (M ↾ (M.E \ Z)) X + ((Z ∩ M.E) ∩ X).ncard := by
  let Y := X ∩ (M.E \ Z)
  let D := (Z ∩ M.E) ∩ X
  have hsub : Y ⊆ X ∩ M.E := fun _ ⟨hx, he, _⟩ => ⟨hx, he⟩
  have hdiff : (X ∩ M.E) \ Y = D := by
    ext e
    simp only [Y, D, mem_sdiff, mem_inter_iff]
    tauto
  have h := (M.eRk_le_eRk_add_eRk_sdiff hsub).trans
    (add_le_add le_rfl (M.eRk_le_encard ((X ∩ M.E) \ Y)))
  rw [M.eRk_inter_ground, hdiff] at h
  have hY := (M.isRkFinite_set Y).eRk_lt_top.ne
  have hD : D.Finite := M.ground_finite.subset (fun _ he => he.1.2)
  have hD' := hD.encard_lt_top.ne
  have hn := ENat.toNat_le_toNat h (by simp [hY, hD'])
  rw [ENat.toNat_add hY hD'] at hn
  simpa only [rk, Matroid.restrict_eRk_eq', ← Set.ncard_def] using hn

/-- Each deleted ground element can reduce the total of the colour-class ranks by
one and increase the total of the mandatory counts by at most `Nat.card G - 1`. -/
theorem singleWeight_deletion_losses_ground [M.Finite] [Finite G] (w : E → G) (Z : Set E)
    (hr : rank (M ↾ (M.E \ Z)) = rank M) :
    let N := M ↾ (M.E \ Z)
    let W := fun e => ({w e} : Set G)
    let d := (Z ∩ M.E).ncard
    upperExcess M W - d ≤ upperExcess N W ∧
      lowerExcess M W - (Nat.card G - 1) * d ≤ lowerExcess N W := by
  classical
  let := Fintype.ofFinite G
  dsimp only
  let N := M ↾ (M.E \ Z)
  let W (e : E) : Set G := {w e}
  let D := Z ∩ M.E
  let hD : D.Finite := M.ground_finite.subset Set.inter_subset_right
  let T := hD.toFinset
  let inColour (g : G) := (T.filter fun e => w e = g).card
  let outOfColour (g : G) := (T.filter fun e => w e ≠ g).card
  have hT : T.card = D.ncard := (Set.ncard_eq_toFinset_card D hD).symm
  have hfilter (p : E → Prop) : (D ∩ {e | p e}).ncard = (T.filter p).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [T]
  have hin : ∑ g, inColour g = T.card :=
    (Finset.card_eq_sum_card_fiberwise (f := w) (fun _ _ => Finset.mem_univ _)).symm
  have hout : ∑ g, outOfColour g = (Nat.card G - 1) * T.card := by
    have hsum : (∑ g, (inColour g + outOfColour g)) = Finset.univ.card * T.card :=
      Finset.sum_const_nat (fun g _ => T.card_filter_add_card_filter_not (fun e => w e = g))
    rw [Finset.sum_add_distrib, hin, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum
    rw [Nat.sub_mul, Nat.one_mul, ← hsum, Nat.add_sub_cancel_left]
  have hupper (g : G) : rk M (fibre W g) ≤ rk N (fibre W g) + inColour g := by
    have hF : fibre W g = {e | w e = g} := by ext e; simp [fibre, W, eq_comm]
    have h := rk_le_rk_restrict_add_deleted (M := M) (fibre W g) Z
    have hcount : (D ∩ fibre W g).ncard = inColour g := by rw [hF, hfilter]
    simpa only [← hcount] using h
  have hlower (g : G) : mandatory N W g ≤ mandatory M W g + outOfColour g := by
    let X := {e | ∃ x ∈ W e, x ≠ g}
    have hX : X = {e | w e ≠ g} := by ext e; simp [X, W]
    have h := rk_le_rk_restrict_add_deleted (M := M) X Z
    have hcount : (D ∩ X).ncard = outOfColour g := by
      rw [hX, hfilter]
      exact congrArg Finset.card (Finset.filter_congr_decidable T _ _)
    change rk M X ≤ rk N X + (D ∩ X).ncard at h
    change rank N - rk N X ≤ rank M - rk M X + outOfColour g
    rw [hcount] at h
    rw [show rank N = rank M from hr]
    omega
  refine ⟨?_, ?_⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hupper g)
    rw [Finset.sum_add_distrib, hin, hT] at hs
    change upperExcess M W - D.ncard ≤ upperExcess N W
    simp only [upperExcess, mass, finsum_eq_sum_of_fintype, show rank N = rank M from hr]
    omega
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hlower g)
    rw [Finset.sum_add_distrib, hout, hT] at hs
    change lowerExcess M W - (Nat.card G - 1) * D.ncard ≤ lowerExcess N W
    simp only [lowerExcess, finsum_eq_sum_of_fintype, show rank N = rank M from hr]
    omega

/-- A finite deletion of size `d` costs at most `d` in the upper statistic and
`(Nat.card G - 1) * d` in the lower statistic when the total rank stays fixed. -/
theorem singleWeight_deletion_losses [M.Finite] [Finite G] (w : E → G) {Z : Set E}
    (hZ : Z.Finite) (hr : rank (M ↾ (M.E \ Z)) = rank M) :
    let N := M ↾ (M.E \ Z)
    let W := fun e => ({w e} : Set G)
    upperExcess M W - Z.ncard ≤ upperExcess N W ∧
      lowerExcess M W - (Nat.card G - 1) * Z.ncard ≤ lowerExcess N W := by
  have hd := Set.ncard_le_ncard (Set.inter_subset_left : Z ∩ M.E ⊆ Z) hZ
  obtain ⟨hu, hl⟩ := singleWeight_deletion_losses_ground (M := M) w Z hr
  exact ⟨(Nat.sub_le_sub_left hd _).trans hu,
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hd) _).trans hl⟩

/-- The quotient margin survives every deletion within budget that preserves total rank. -/
theorem LinearModel.robust_of_singleWeight_margin [M.Finite] [AddCommGroup G] [Finite G] [Nontrivial G]
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (h : LinearModel M 𝕜) (w : E → G) (b : ℕ)
    (hdelete : ∀ Z : Set E, Z.ncard ≤ b → rank (M ↾ (M.E \ Z)) = rank M)
    (hmargin : ∀ L : AddSubgroup G, L ≠ ⊤ →
      let W := project (QuotientAddGroup.mk' L) (fun e => ({w e} : Set G))
      Nat.card (G ⧸ L) ≤
        1 + max (upperExcess M W - b) (lowerExcess M W - (Nat.card (G ⧸ L) - 1) * b)) :
    Robust M (fun e => ({w e} : Set G)) b := by
  have hambient : (univ : Set E).ncard ≠ 0 := by
    intro hz
    have hr := (hdelete univ (by simp [hz])).symm
    rw [Set.sdiff_univ, show rank (M ↾ ∅) = 0 by simp [rank]] at hr
    have hrk (X : Set E) : rk M X = 0 := by
      have hfin := M.eRank_ne_top_iff.mpr inferInstance
      have hle := ENat.toNat_le_toNat (M.eRk_le_eRank X) hfin
      exact Nat.eq_zero_of_le_zero (hr ▸ hle)
    let L : AddSubgroup G := ⊥
    have hL : L ≠ ⊤ := bot_ne_top
    have : Nontrivial (G ⧸ L) := QuotientAddGroup.nontrivial_iff.mpr hL
    have hlarge : 1 < Nat.card (G ⧸ L) := Finite.one_lt_card
    have hsmall := hmargin L hL
    dsimp only at hsmall
    simp [upperExcess, mass, lowerExcess, hr, hrk] at hsmall
    omega
  have : Finite E := Finite.of_finite_univ (Set.finite_of_ncard_ne_zero hambient)
  let W (e : E) : Set G := {w e}
  have hv : Valid W := fun _ => Set.singleton_nonempty _
  intro Z hZ s
  let N := M ↾ (M.E \ Z)
  have hr := hdelete Z hZ
  have hcover : sums N W = univ := by
    apply ((h.restrict (M.E \ Z)).twoSided hv (fun _ => Set.finite_singleton _)).cover hv
    intro L hL
    let q := QuotientAddGroup.mk' L
    let V (e : E) : Set (G ⧸ L) := {q (w e)}
    have hp : project q W = V := funext fun _ => Set.image_singleton
    have hm := hmargin L hL
    change Nat.card (G ⧸ L) ≤ 1 + max (upperExcess M (project q W) - b)
      (lowerExcess M (project q W) - (Nat.card (G ⧸ L) - 1) * b) at hm
    rw [hp] at hm
    change Nat.card (G ⧸ L) ≤ 1 + max (upperExcess N (project q W)) (lowerExcess N (project q W))
    rw [hp]
    obtain ⟨hu, hl⟩ := singleWeight_deletion_losses (M := M) (q ∘ w) (Set.toFinite Z) hr
    apply hm.trans
    apply Nat.add_le_add_left
    exact max_le_max ((Nat.sub_le_sub_left hZ _).trans hu)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hZ) _).trans hl)
  have hs : s ∈ sums N W := hcover.symm ▸ mem_univ s
  obtain ⟨B, hB⟩ := mem_sums_iff_exists_hits.mp hs
  exact ⟨B, hB.of_restrict_sdiff hr⟩

end SS3
