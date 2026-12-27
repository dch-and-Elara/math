import Network.AlignProjection
import Mathlib.RingTheory.Finiteness.Basic
namespace Network.Align
open Module Submodule Finset
variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E] {D : Dimension K E}

structure Diagram {V : Type*} [Fintype V] [DecidableEq V] (D : Dimension K E)
    (S : SideGraph V) (d : ℝ) (T : Submodule K E) where
  image : V → Submodule K E
  inside : ∀ i, image i ≤ T
  fg : ∀ i, (image i).FG
  ranks : ∀ i, d ≤ D.dim (image i)
  disjoint_interference : ∀ i, Disjoint (image i) ((interference S i).sup image)

private theorem fano_pair_interference : ∀ i j, i ≠ j →
    j ∈ fanoUnknown i ∨ i ∈ fanoUnknown j := by decide


set_option maxHeartbeats 2400000 in
theorem fano_margin {d : ℝ} {T : Submodule K E} (F : Diagram D fanoSide d T) :
    58*d ≤ 19*D.dim T := by
  let H := F.image
  let B := D.dim T
  have hd (i : Fin 7) : d ≤ D.dim (H i) := F.ranks i
  have hi (i : Fin 7) : H i ≤ T := F.inside i
  have hdis (i : Fin 7) : Disjoint (H i) ((fanoUnknown i).sup H) := by
    simpa only [interference_fano] using F.disjoint_interference i
  have hpairs (i j : Fin 7) (hij : i ≠ j) : Disjoint (H i) (H j) := by
    rcases fano_pair_interference i j hij with h | h
    · exact (hdis i).mono_right (le_sup h)
    · exact ((hdis j).mono_right (le_sup h)).symm
  have sup_rank {X Y : Submodule K E} (h : Disjoint X Y) :
      D.dim (X ⊔ Y : Submodule K E) = D.dim X + D.dim Y := by
    have he := D.modular X Y
    rwa [h.eq_bot, D.bot, add_zero] at he
  have hpair (i j : Fin 7) (hij : i ≠ j) : 2*d ≤ D.dim (H i ⊔ H j) := by
    rw [sup_rank (hpairs i j hij)]
    linarith only [hd i, hd j]
  have hline (i j k l : Fin 7) (he : fanoUnknown i = {j,k,l}) :
      D.dim (H j ⊔ (H k ⊔ H l) : Submodule K E) + d ≤ B := by
    have hx : (fanoUnknown i).sup H = H j ⊔ (H k ⊔ H l) := by
      rw [he, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    have h0 := sup_rank (hdis i)
    rw [hx] at h0
    have h1 := D.mono (sup_le (hi i) (sup_le (hi j) (sup_le (hi k) (hi l))))
    change _ ≤ B at h1
    linarith only [h0, h1, hd i]
  let P := H 3 ⊓ (H 0 ⊔ H 1)
  let Q := H 4 ⊓ (H 1 ⊔ H 2)
  let R := H 5 ⊓ (H 0 ⊔ H 2)
  have htrim (j k l : Fin 7) (hkl : k ≠ l)
      (hu : D.dim (H j ⊔ (H k ⊔ H l) : Submodule K E) + d ≤ B) :
      4*d ≤ D.dim (H j ⊓ (H k ⊔ H l) : Submodule K E) + B := by
    have h := D.modular (H j) (H k ⊔ H l)
    linarith only [hu,h,hd j,hpair k l hkl]
  have hP := htrim 3 0 1 (by decide) (hline 5 3 0 1 (by decide))
  have hQ := htrim 4 1 2 (by decide) (hline 0 4 1 2 (by decide))
  have hR := htrim 5 0 2 (by decide) (hline 6 5 0 2 (by decide))
  have hcorner (j k : Fin 7) (hj : j ≠ k) (S : Submodule K E) (hS : S ≤ H k)
      (hs : 4*d ≤ D.dim S + B)
      (ht : D.dim (H 6 ⊔ (H j ⊔ H k) : Submodule K E) + d ≤ B) :
      D.dim (H 6) + 6*d ≤ D.dim (H 6 ⊓ (H j ⊔ S) : Submodule K E) + 2*B := by
    have he := D.modular (H 6) (H j ⊔ S)
    rw [sup_rank ((hpairs j k hj).mono_right hS)] at he
    have hle := D.mono (sup_le_sup_left (sup_le_sup_left hS (H j)) (H 6))
    linarith only [hs,ht,he,hle,hd j]
  let WP := H 6 ⊓ (H 2 ⊔ P)
  let WQ := H 6 ⊓ (H 0 ⊔ Q)
  let WR := H 6 ⊓ (H 1 ⊔ R)
  have hWP : D.dim (H 6) + 6*d ≤ D.dim WP + 2*B :=
    hcorner 2 3 (by decide) P inf_le_left hP (hline 1 6 2 3 (by decide))
  have hWQ : D.dim (H 6) + 6*d ≤ D.dim WQ + 2*B :=
    hcorner 0 4 (by decide) Q inf_le_left hQ (hline 3 6 0 4 (by decide))
  have hWR : D.dim (H 6) + 6*d ≤ D.dim WR + 2*B :=
    hcorner 1 5 (by decide) R inf_le_left hR (hline 4 6 1 5 (by decide))
  have inter_rank (X Y : Submodule K E) (hx : X ≤ H 6) (hy : Y ≤ H 6) :
      D.dim X + D.dim Y ≤ D.dim (X ⊓ Y : Submodule K E) + D.dim (H 6) := by
    have hs := D.mono (sup_le hx hy)
    have he := D.modular X Y
    linarith only [hs,he]
  let W := WP ⊓ (WQ ⊓ WR)
  have hw : 19*d ≤ D.dim W + 6*B := by
    have h1 := inter_rank WQ WR inf_le_left inf_le_left
    have h2 := inter_rank WP (WQ ⊓ WR) inf_le_left (inf_le_left.trans inf_le_left)
    change D.dim WP + D.dim (WQ ⊓ WR : Submodule K E) ≤ D.dim W + D.dim (H 6) at h2
    linarith only [h1,h2,hWP,hWQ,hWR,hd 6]
  have hin : Disjoint (H 0) (H 1 ⊔ H 2) :=
    (hdis 0).mono_right (sup_le (le_sup (by decide)) (le_sup (by decide)))
  have hprojection := fano_projected_dimension D (H 0) (H 1) (H 2) P Q R W hin
    (hpairs 1 2 (by decide)) inf_le_right inf_le_right inf_le_right
    (inf_le_left.trans inf_le_right) (inf_le_right.trans (inf_le_left.trans inf_le_right))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))
    ((hpairs 3 0 (by decide)).mono_left inf_le_left)
    ((hpairs 3 1 (by decide)).mono_left inf_le_left)
    ((hpairs 4 1 (by decide)).mono_left inf_le_left)
    ((hpairs 6 2 (by decide)).mono_left (inf_le_left.trans inf_le_left))
  have hfinal := hline 2 3 4 5 (by decide)
  have hfin := D.mono (show P ⊔ (Q ⊔ R) ≤ H 3 ⊔ (H 4 ⊔ H 5) from
    sup_le_sup inf_le_left (sup_le_sup inf_le_left inf_le_left))
  change 58*d ≤ 19*B
  linarith only [hprojection,hfinal,hfin,hw]

#print axioms fano_margin
end Network.Align
