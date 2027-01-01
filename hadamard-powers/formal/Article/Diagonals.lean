import Article.Velocity

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

theorem Null.corners (a : Seed q 2 o K) (p : 0<q) (d : Null q K X) (t : Level X)
    (r : (graph K).Adj (i,j) (h,l)) : X i j + X i l=X h j+X h l := by
  let f (y) := (X i y:ℂ)-X h y
  have m := a.balanced i h r.1
  have k (n : ℕ) (w : n∈range q) :
      ∑ y,quot (K i) (K h) y^n * f y = 0 := by
    rcases Nat.eq_zero_or_pos n with e|e
    · subst n
      simp only [pow_zero,one_mul,f,sum_sub_distrib,←Complex.ofReal_sum,t i h,sub_self]
    exact d _ _ r.1 n e (mem_range.mp w)
  have b := invert p m.1 (m.1 j (mem_univ _)) f
  rw [sum_eq_zero (fun y hy => by rw [k y hy,zero_div]),a.block r,
    sum_insert (by simp [r.2.1]),sum_singleton] at b
  have u := (mul_eq_zero.mp b.symm).resolve_left (by positivity)
  have y := congrArg Complex.re u
  simp [f] at y
  linarith

theorem aligned (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q)
    (u : Null q K X) (w : Null q (tr K) (rev X)) (t : Level X) (s : Level (rev X)) :
    Parallel K X := by
  intro i j h l r
  have g := u.corners a p t r
  have b := w.corners (a.transpose p n le_rfl) p s (cross_tr r)
  unfold rev at b
  linarith

theorem Parallel.null (a : Seed q 2 o K) (d : Parallel K X) : Null q K X := by
  intro i h b k _ _
  obtain ⟨f,t⟩ := a.partners b
  let g (j) := quot (K i) (K h) j^k * ((X i j:ℂ)-X h j)
  have m (j) : g (f j) = -g j := by
    have r := t j
    have q := (corner a.torus.on b r.2.1).mp r
    unfold g
    rw [d _ _ _ _ (opposite r),d _ _ _ _ r,q]
    ring
  have w := Equiv.sum_comp f g
  simp only [m,sum_neg_distrib] at w
  exact (neg_eq_self.mp w : ∑ j,g j=0)

theorem parallel_tangent (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q)
    (t : Parallel K X) : Tangent q o K (normalize o X) := by
  refine ⟨normalize_flat _ _,(t.null a).changed a.exact.2 _ _,?_⟩
  rw [normalize,swap_adjust]
  exact (t.flip.null (a.transpose p n le_rfl)).changed a.exact.flip.2 _ _

theorem tangent_iff (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q) :
    Tangent q o K Y ↔ ∃ X,Parallel K X ∧ normalize o X=Y := by
  constructor
  · rintro ⟨w,u,t⟩
    let : Nonempty I := ⟨o⟩
    have k := centered Y
    refine ⟨center Y,aligned a p n (u.changed a.exact.2 _ _) ?_ k.1 k.2,flat_adjust _ _ w⟩
    rw [center,swap_adjust]
    exact t.changed a.exact.flip.2 _ _
  rintro ⟨X,a',rfl⟩
  exact parallel_tangent a p n a'

end
end PhasePowers
