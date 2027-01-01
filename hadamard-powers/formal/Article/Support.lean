import Article.Parity
import Article.Allocation

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

structure Ready (q : ℕ) (ε δ : ℝ) (o : I) (H : Mat I) : Prop where
  index : 2≤q
  size : Fintype.card I=2*q
  en : 0≤ε
  es : ε≤1/100
  dn : 0≤δ
  ds : δ≤1/1000
  torus : Torus o H
  rows : Approx q ε H
  cols : Approx q ε (tr H)
  cost : ∀ v : I→ℂ,Moment q ε v → 4*cost v (q-1)≤δ^2

def active (δ : ℝ) (H : Mat I) := univ.filter fun i => 16*δ < ‖product (H i)-1‖

@[simp] theorem mem_active : i∈active δ H ↔ 16*δ < ‖product (H i)-1‖ := by simp [active]

namespace Ready
variable (d : Ready q ε δ o H)
include d

theorem pos : 0<q := by have := d.index;omega
theorem flip : Ready q ε δ o (tr H) :=
  ⟨d.index,d.size,d.en,d.es,d.dn,d.ds,d.torus.flip,d.cols,d.rows,d.cost⟩

theorem pair (a : i≠h) : Pair q δ (quot (H i) (H h)) :=
  ⟨d.pos,d.dn,d.size,quot_on (d.torus.on _) (d.torus.on _),
    ⟨o,by simp [quot,d.torus.col]⟩,d.cost _ (d.rows i h a)⟩

theorem line (a : i≠o) : Pair q δ (H i) := by
  have u := d.pair a
  rwa [show quot (H i) (H o)=H i by ext;simp [quot,d.torus.row]] at u

theorem zero : o∉active δ H := by
  simp [product,d.torus.row]
  linarith [d.dn]

theorem nonzero (a : i∈active δ H) : i≠o := by rintro rfl;exact d.zero a

theorem set_size (a : i∈active δ H) : (dark q δ (H i)).card=q :=
  ((d.line (d.nonzero a)).sizes (mem_active.mp a)).1

theorem near (i j) : ‖H i j^q-1‖≤δ ∨ ‖H i j^q-product (H i)‖≤δ := by
  by_cases a : i=o
  · left;simp [a,d.torus.row,d.dn]
  exact (d.line a).near _

theorem small {t : ℝ} (a : 0≤t) (r : ‖product (H i)-1‖≤t) (j) :
    ‖H i j^q-1‖≤δ+t := by
  rcases d.near i j with b|b
  · linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b r)

theorem inactive (a : i∉active δ H) (j) : ‖H i j^q-1‖≤17*δ := by
  have b := le_of_not_gt (mt mem_active.mpr a)
  linarith [d.small (by linarith [d.dn]) b j]

theorem same_support (a : i∈active δ H) (b : h∈active δ H) :
    dark q δ (H i)=dark q δ (H h) := by
  by_cases e : i=h
  · rw [e]
  refine eq_of_subset_of_card_le ?_ (by rw [d.set_size a,d.set_size b])
  intro j t
  by_contra y
  have f := (d.line (d.nonzero a)).far t
  have g := le_of_not_gt (mt dark_mem.mpr y)
  have w := div_close (z:=H i j^q) ((d.torus.on h j).pow q)
    (d.torus.on i).all On.one
  rw [div_one] at w
  have v := (d.pair e).near j
  rw [quot_prod,quot,div_pow] at v
  have r := mem_active.mp a
  have u := mem_active.mp b
  have m := d.dn
  rcases v with k|k
  · rw [norm_sub_rev] at w
    linarith [norm_sub_le_norm_sub_add_norm_sub (product (H i)) (H i j^q/H h j^q) 1]
  have l := norm_sub_le_norm_sub_add_norm_sub (product (H i)/product (H h))
    (H i j^q/H h j^q) (product (H i))
  rw [norm_sub_rev (product (H i)/product (H h)) (H i j^q/H h j^q)] at l
  have j := (d.torus.on h).all.div_flip On.one (product (H i))
  rw [div_one,(d.torus.on i).all.norm,one_mul] at j
  rw [j] at l
  linarith
end Ready

end
end PhasePowers
