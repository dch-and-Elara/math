import Article.Support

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

variable {a j : I}

theorem large (l : 64*δ < ‖product (H a)-1‖) : a∈active δ H :=
  mem_active.mpr (by linarith [d.dn])

theorem column (l : 64*δ < ‖product (H a)-1‖) (y : j∈dark q δ (H a)) :
    ‖product (tr H j)-product (H a)‖≤2*δ ∧ 62*δ<‖product (tr H j)-1‖ := by
  have m := d.large l
  have w := (d.line (d.nonzero m)).far y
  have k := (d.flip.near j a).resolve_left (not_le.mpr ((dark_mem (v:=H a) (i:=j)).mp y))
  change ‖H a j^q-product (tr H j)‖≤δ at k
  rw [norm_sub_rev] at k
  have b := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k w)
  rw [show δ+δ=2*δ by ring] at b
  refine ⟨b,?_⟩
  rw [norm_sub_rev] at b
  linarith [norm_sub_le_norm_sub_add_norm_sub (product (H a)) (product (tr H j)) 1]

theorem column_dark (l : 64*δ < ‖product (H a)-1‖) (y : j∈dark q δ (H a)) :
    dark q δ (tr H j)=active δ H := by
  have z := (d.column l y).2
  have r : j∈active δ (tr H) := mem_active.mpr (by linarith [d.dn])
  ext i
  constructor
  · intro b
    by_contra u
    have w := (d.flip.line (d.flip.nonzero r)).far b
    change ‖H i j^q-product (tr H j)‖≤δ at w
    rw [norm_sub_rev] at w
    linarith [d.inactive u j,d.dn,norm_sub_le_norm_sub_add_norm_sub (product (tr H j)) (H i j^q) 1]
  intro b
  have p := d.same_support (d.large l) b
  rw [p] at y
  exact dark_mem.mpr ((dark_mem (v:=H i) (i:=j)).mp y)

theorem rectangle (l : 64*δ < ‖product (H a)-1‖) :
    Shape q o (active δ H) (dark q δ (H a)) := by
  have h := d.set_size (d.large l)
  obtain ⟨j,t⟩ := card_pos.mp (show 0<(dark q δ (H a)).card from h.symm ▸ d.pos)
  refine ⟨?_,h,d.zero,by simp [d.torus.col,d.dn]⟩
  rw [←d.column_dark l t]
  exact d.flip.set_size (mem_active.mpr (by linarith [(d.column l t).2,d.dn]))

theorem inside (l : 64*δ < ‖product (H a)-1‖) (b : i∈active δ H)
    (u : j∈dark q δ (H a)) : ‖H i j^q-product (H a)‖≤3*δ := by
  have k := d.column l u
  have p : j∈active δ (tr H) := mem_active.mpr (by linarith [k.2,d.dn])
  have r := (d.flip.line (d.flip.nonzero p)).far
    (show i∈dark q δ (tr H j) by rw [d.column_dark l u];exact b)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add r k.1).trans (by linarith))

theorem outside (l : 64*δ < ‖product (H a)-1‖) (b : i∉active δ H)
    (u : j∈dark q δ (H a)) : ‖H i j^q-1‖≤δ := by
  rw [←d.column_dark l u] at b
  exact le_of_not_gt (mt (dark_mem (v:=tr H j) (i:=i)).mpr b)

theorem products (l : 64*δ < ‖product (H a)-1‖) (b : i∈active δ H) :
    ‖product (H i)-product (H a)‖≤4*δ := by
  obtain ⟨j,t⟩ := card_pos.mp (show 0<(dark q δ (H a)).card by rw [(d.rectangle l).Ssize];exact d.pos)
  have r := d.inside l b t
  rw [d.same_support (d.large l) b] at t
  have k := (d.line (d.nonzero b)).far t
  rw [norm_sub_rev] at k
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add k r).trans (by linarith))

theorem adjusted (l : 64*δ < ‖product (H a)-1‖) (w : z^q=product (H a)) (i j) :
    ‖twist H (active δ H) (dark q δ (H a)) z⁻¹ i j^q-1‖ ≤ 17*δ := by
  unfold twist;split
  next b =>
    rw [mul_pow,inv_pow,w,←div_eq_mul_inv,(d.torus.on _).all.div_one]
    linarith [d.inside l b.1 b.2,d.dn]
  next b =>
    by_cases m : i∈active δ H
    · have g : j∉dark q δ (H i) := by rw [d.same_support m (d.large l)];tauto
      have u := le_of_not_gt (mt dark_mem.mpr g)
      linarith [d.dn]
    exact d.inactive m _

end Ready
end
end PhasePowers
