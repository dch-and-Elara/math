import Article.Rectangle
import Article.Snap

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

namespace Ready
variable (d : Ready q ε δ o H)
include d

variable {a : I} (l : 64*δ < ‖product (H a)-1‖) (u : i∈active δ H) (w : h∉active δ H)
include l u w

theorem cross_gap : 44*δ<‖product (quot (H i) (H h))-1‖ := by
  have e := d.products l u
  rw [norm_sub_rev] at e
  have g := le_of_not_gt (mt mem_active.mpr w)
  rw [quot_prod,(d.torus.on h).all.div_one]
  linarith [norm_sub_le_norm_sub_add_norm_sub (product (H a)) (product (H i)) 1,
    norm_sub_le_norm_sub_add_norm_sub (product (H i)) (product (H h)) 1]

theorem cross_dark :
    dark q δ (quot (H i) (H h))=dark q δ (H a) := by
  have t := d.pair (show i≠h by rintro rfl;contradiction)
  have c := d.cross_gap l u w
  symm
  apply eq_of_subset_of_card_le _ (by
    rw [(t.sizes (by linarith [d.dn])).1,(d.rectangle l).Ssize])
  intro j m
  rw [dark_mem,quot,div_pow]
  have g := div_close (z:=H i j^q) ((d.torus.on h j).pow q)
    (d.torus.on a).all On.one
  rw [div_one,norm_sub_rev _ (product (H a))] at g
  linarith [d.inside l u m,d.outside l w m,d.dn,
    norm_sub_le_norm_sub_add_norm_sub (product (H a)) (H i j^q/H h j^q) 1]

theorem cross_raw {k : ℕ} (b : 0<k) (r : k<q) :
    ‖∑ j∈dark q δ (H a),quot (H i) (H h) j^k‖≤2*k*δ := by
  have t := d.pair (show i≠h by rintro rfl;contradiction)
  have c := d.cross_gap l u w
  rw [←d.cross_dark l u w]
  have v : 16*δ<‖product (quot (H i) (H h))-1‖ := by linarith [d.dn]
  exact t.restricted (add_comm _ _) t.unit.all On.one v (fun _ h => t.far h)
    (t.sizes v).1 b r

theorem cross_match (p : On z)
    (r : Snap q (34*δ) o (twist H (active δ H) (dark q δ (H a)) z⁻¹) K) :
    Uniform q 1 (dark q δ (H a)) (quot (K i) (K h)) ∧
    Uniform q 1 (univ \ dark q δ (H a)) (quot (K i) (K h)) := by
  have t := d.pair (show i≠h by rintro rfl;contradiction)
  have c := d.cross_gap l u w
  have v : 16*δ<‖product (quot (H i) (H h))-1‖ := by linarith [d.dn]
  have f := quot_root (r.powers i) (r.powers h)
  have m := d.cross_dark l u w
  have adj := d.torus.reverse (d.rectangle l) p.inv
  constructor
  · refine t.assign (add_comm _ _) t.unit.all On.one v ?_ (d.rectangle l).Ssize
      (fun j _ => f j) (x:=z) ?_
    · intro j hj;apply t.far;rw [m];exact hj
    intro j hj
    have k := r.ratios adj i h j
    rw [cross_quot u w,ite_eq_left hj,←p.scale (z⁻¹*_-_),mul_sub,mul_inv_cancel_left₀ p.nz] at k
    linarith [d.ds]
  refine t.assign rfl On.one t.unit.all (by rw [norm_sub_rev];exact v) ?_
    (by rw [←m];exact (t.sizes v).2) (fun j _ => f j) (x:=1) ?_
  · intro j hj
    apply le_of_not_gt
    intro b
    apply (mem_sdiff.mp hj).2
    rw [←m];exact dark_mem.mpr b
  intro j hj
  have k := r.ratios adj i h j
  rw [cross_quot u w,ite_eq_right (mem_sdiff.mp hj).2] at k
  rw [one_mul];linarith [d.ds]

end Ready
end
end PhasePowers
