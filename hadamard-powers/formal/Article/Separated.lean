import Article.Clustering
import Article.Secant

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {v : I→ℂ}

structure Pair (q : ℕ) (δ : ℝ) (v : I→ℂ) : Prop where
  pos : 0<q
  nn : 0≤δ
  size : Fintype.card I=2*q
  unit : UnitVec v
  fixed : ∃ i,v i=1
  budget : 4*cost v (q-1)≤δ^2

def dark (q : ℕ) (δ : ℝ) (v : I→ℂ) := univ.filter fun i => δ < ‖v i^q-1‖

@[simp] theorem dark_mem {i : I} : i∈dark q δ v ↔ δ<‖v i^q-1‖ := by simp [dark]

namespace Pair
variable (d : Pair q δ v)
include d

theorem near (i : I) : ‖v i^q-1‖ ≤ δ ∨ ‖v i^q-product v‖≤δ := by
  by_contra! h
  have r := (polygon d.pos d.size d.unit d.fixed i).trans d.budget
  exact (mul_lt_mul'' h.1 h.2 d.nn d.nn).not_ge
    (by simpa [sq] using r)

theorem far {i} (b : i∈dark q δ v) : ‖v i^q-product v‖≤δ :=
  (d.near i).resolve_left (not_le.mpr (dark_mem.mp b))

theorem no_pair {s : Finset I} {t r : ℂ} (e : t+r=1+product v)
    (ut : On t) (ur : On r) (a : 16*δ < ‖t-r‖) (k : ∀ i∈s,‖v i^q-t‖≤δ)
    {i j} (u : i∈s) (w : j∈s) (c : q*‖v i-v j‖≤1/2) : i=j := by
  by_contra n
  have y := pair_gap d.pos d.size d.unit d.fixed n c
  rw [←e] at y
  have b : ‖t-r‖ ≤ ‖v i^q + v j^q - (t+r)‖+‖v i^q-t‖+‖v j^q-t‖ := by
    conv_lhs => rw [show t-r = (v i^q+v j^q-(t+r)) - (v i^q-t) - (v j^q-t) by ring]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have h := ut.range ur
  nlinarith [k i u,k j w,d.budget,d.nn]

theorem inject {s : Finset I} {t r : ℂ} (e : t+r=1+product v)
    (ut : On t) (ur : On r) (a : 16*δ < ‖t-r‖) (k : ∀ i∈s,‖v i^q-t‖≤δ)
    {f : I→ℂ} (b : ∀ i∈s,q*‖v i-f i‖ ≤ 1/4) :
    Set.InjOn f ↑s := by
  intro i hi j hj p
  apply d.no_pair e ut ur a k hi hj
  have h := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (v i) (f i) (v j))
    (Nat.cast_nonneg (α:=ℝ) q)
  rw [norm_sub_rev (f i) (v j),p] at h
  have u := b i hi
  rw [p] at u
  linarith [b j hj]

theorem small {s : Finset I} {t r : ℂ} (e : t+r=1+product v)
    (ut : On t) (ur : On r) (a : 16*δ < ‖t-r‖) (k : ∀ i∈s,‖v i^q-t‖≤δ) :
    s.card ≤ q := by
  obtain ⟨x,p,m,_⟩ := short_root d.pos ut
  choose f h y using fun i => nearest d.pos (d.unit i) ut
  have b : ∀ i∈s,q*‖v i-f i‖≤1/4 :=
    fun i hi => by linarith [y i,k i hi,ut.range ur]
  have l := d.inject e ut ur a k b
  have r : Set.InjOn (fun i => f i/x) ↑s :=
    fun i hi j hj eq => l hi hj ((div_left_inj₀ p.nz).mp eq)
  conv_rhs => rw [←root_count d.pos]
  refine card_le_card_of_injOn (fun i => f i/x) ?_ r
  intro i _
  exact (root_iff d.pos).mpr (by rw [div_pow,h i,m,div_self ut.nz])

theorem sizes (h : 16*δ < ‖product v-1‖) :
    (dark q δ v).card=q ∧ (univ \ dark q δ v).card=q := by
  have k := d.small (add_comm _ _) d.unit.all On.one h (fun _ m => d.far m)
  have u := d.small (s:=univ \ dark q δ v) (by rfl) On.one d.unit.all
    (by rwa [norm_sub_rev]) (fun i hi => le_of_not_gt (mt dark_mem.mpr (mem_sdiff.mp hi).2))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,d.size] at u ⊢
  omega
end Pair

end
end PhasePowers
