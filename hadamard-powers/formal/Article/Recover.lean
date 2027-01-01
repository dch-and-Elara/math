import Article.Crossing

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

namespace Ready
variable (d : Ready q ε δ o H)
include d

theorem simple (s : ∀ i,‖product (H i)-1‖≤64*δ) :
    ∃ K,Seed q 2 o K ∧ Snap q (130*δ) o H K := by
  have g (i j) : ‖H i j^q-1‖ ≤ 65*δ := by
    linarith [d.small (by linarith [d.dn]) (s i) j]
  obtain ⟨K,t⟩ := snap_exists d.pos d.torus g
  rw [show 2*(65*δ)=130*δ by ring] at t
  refine ⟨K,⟨t.torus,t.powers,?_⟩,t⟩
  intro i h y
  refine rounded (quot_on (d.torus.on i) (d.torus.on h)) (d.rows _ _ y)
    d.pos d.en d.es d.size le_rfl (quot_root (t.powers _) (t.powers _)) ?_
  exact fun j => by linarith [t.ratios d.torus i h j,d.ds]

theorem separated {a} (l : 64*δ<‖product (H a)-1‖) (u : On z) (w : z^q=product (H a)) :
    ∃ K,Seed q 2 o K ∧ Admissible q o K (active δ H) (dark q δ (H a)) ∧
      Snap q (34*δ) o (twist H (active δ H) (dark q δ (H a)) z⁻¹) K := by
  have k := d.rectangle l
  have r := d.torus.reverse k u.inv
  obtain ⟨K,t⟩ := snap_exists d.pos r (d.adjusted l w)
  rw [show 2*(17*δ)=34*δ by ring] at t
  refine ⟨K,⟨t.torus,t.powers,?_⟩,⟨k,fun i m j p => (d.cross_match l m p u t).1⟩,t⟩
  intro i h y
  by_cases m : i∈active δ H ↔ h∈active δ H
  · refine rounded (quot_on (d.torus.on i) (d.torus.on h)) (d.rows _ _ y)
      d.pos d.en d.es d.size le_rfl (quot_root (t.powers _) (t.powers _)) ?_
    intro j
    have b := t.ratios r i h j
    rw [same_quot _ u.inv m] at b
    linarith [d.ds]
  by_cases b : i∈active δ H
  · obtain ⟨g,w⟩ := d.cross_match l b (h:=h) (by tauto) u t
    exact g.merge w
  obtain ⟨g,w⟩ := d.cross_match l (i:=h) (by tauto) b u t
  exact (g.merge w).reverse

theorem odd_small (f : Odd q) (i) : ‖product (H i)-1‖≤64*δ := by
  by_contra! h
  obtain ⟨z,w,p,_⟩ := short_root d.pos (d.torus.on i).all
  obtain ⟨K,a,t,_⟩ := d.separated h w p
  exact Nat.not_even_iff_odd.mpr f (even_rectangle a d.index d.size t)

theorem dichotomy :
    (∃ K, Seed q 2 o K ∧ Snap q (130*δ) o H K) ∨
    (∃ (a : I) (z : ℂ) (K : Mat I),64*δ<‖product (H a)-1‖ ∧ On z ∧
      z^q=product (H a) ∧ Seed q 2 o K ∧ Admissible q o K (active δ H) (dark q δ (H a)) ∧
      Snap q (34*δ) o (twist H (active δ H) (dark q δ (H a)) z⁻¹) K) := by
  by_cases b : ∀ i,‖product (H i)-1‖≤64*δ
  · exact Or.inl (d.simple b)
  push Not at b
  obtain ⟨i,v⟩ := b
  obtain ⟨z,w,p,_⟩ := short_root d.pos (d.torus.on i).all
  obtain ⟨K,e⟩ := d.separated v w p
  exact Or.inr ⟨i,z,K,v,w,p,e⟩

end Ready
end
end PhasePowers
