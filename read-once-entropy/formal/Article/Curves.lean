import Article.Potential
namespace ReadOnce
open Real Set Filter Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- Differentiate the two halves separately. At a crossing the coefficient
of the derivative of the minimum vanishes. -/
theorem along {x y : ℝ → ℝ} {S : Set ℝ} {t u v : ℝ} (ht : t ∈ S)
    (a : MapsTo x S (Ici 1)) (b : MapsTo y S (Ici 1))
    (dx : HasDerivWithinAt x u S t) (dy : HasDerivWithinAt y v S t) :
    HasDerivWithinAt (fun z => V (x z) (y z))
      (partialY (y t) (x t)*u + partialY (x t) (y t)*v) S t := by
  have i : 1 ≤ x t := a ht
  have j : 1 ≤ y t := b ht
  have n : x t+y t ≠ 0 := by linarith
  have dt : HasDerivWithinAt (fun z => time (x z) (y z))
      (-2*(u+v)/(x t+y t)^2) S t := by
    convert (hasDerivWithinAt_const t S (2:ℝ)).div (dx.add dy) n using 1
    <;> first | rfl | (simp only [Pi.add_apply]; ring)
  let w := partialY (y t) (x t)*u + partialY (x t) (y t)*v
  have left (e : x t ≤ y t) : HasDerivWithinAt (fun z => V (x z) (y z)) w
      (S ∩ {z | x z ≤ y z}) t := by
    have c := ((tail_deriv_closed i).comp t dx a).sub (dt.mul ((deriv_G _).comp_hasDerivWithinAt t dx))
    have eq : w = D (x t)/x t*u -
        (-2*(u+v)/(x t+y t)^2*G (x t) + time (x t) (y t)*(D (x t)*u)) := by
      unfold w partialY
      rw [min_eq_right e,min_eq_left e,ite_eq_left e, time_swap (y t) (x t),add_comm (y t) (x t)]
      rcases e.eq_or_lt with l|l
      · rw [l,time_diag];ring
      rw [ite_eq_right l.not_ge];ring
    rw [eq]
    exact c.congr_mono (fun _ h => by rw [V,min_eq_left h.2];rfl)
      (by rw [V,min_eq_left e];rfl) inter_subset_left
  have right (e : y t ≤ x t) : HasDerivWithinAt (fun z => V (x z) (y z)) w
      (S ∩ {z | y z ≤ x z}) t := by
    have c := ((tail_deriv_closed j).comp t dy b).sub (dt.mul ((deriv_G _).comp_hasDerivWithinAt t dy))
    have eq : w = D (y t)/y t*v -
        (-2*(u+v)/(x t+y t)^2*G (y t) + time (x t) (y t)*(D (y t)*v)) := by
      unfold w partialY
      rw [min_eq_left e,min_eq_right e,ite_eq_left e,time_swap (y t) (x t),add_comm (y t) (x t)]
      rcases e.eq_or_lt with l|l
      · rw [l,time_diag];ring
      rw [ite_eq_right l.not_ge];ring
    rw [eq]
    exact c.congr_mono (fun _ h => by rw [V,min_eq_right h.2];rfl)
      (by rw [V,min_eq_right e];rfl) inter_subset_left
  rcases lt_trichotomy (x t) (y t) with e|e|e
  · exact (left e.le).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      ((tendsto_order.1 (dx.continuousWithinAt.sub dy.continuousWithinAt) |>.2 0
        (sub_neg.mpr e)).mono fun _ h => (sub_neg.mp h).le))
  · exact ((left e.le).union (right e.ge)).mono fun z hz =>
      (le_total (x z) (y z)).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  exact (right e.le).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    ((tendsto_order.1 (dy.continuousWithinAt.sub dx.continuousWithinAt) |>.2 0
      (sub_neg.mpr e)).mono fun _ h => (sub_neg.mp h).le))

def lineFee (r s u v : ℝ → ℝ) (t : ℝ) :=
  fee (s t)/(r t+s t)^2*u t + fee (r t)/(r t+s t)^2*v t

structure Segment (r s u v : ℝ → ℝ) (a b : ℝ) : Prop where
  order : a ≤ b
  x : MapsTo r (Icc a b) (Ici (1/2))
  y : MapsTo s (Icc a b) (Ici (1/2))
  dx : ∀ t ∈ Icc a b, HasDerivWithinAt r (u t) (Icc a b) t
  dy : ∀ t ∈ Icc a b, HasDerivWithinAt s (v t) (Icc a b) t
  cu : ContinuousOn u (Icc a b)
  cv : ContinuousOn v (Icc a b)
  pos : ∀ t ∈ Ioo a b, 0 ≤ u t ∧ 0 ≤ v t

theorem segment_bound {r s u v : ℝ → ℝ} {a b : ℝ} (j : Segment r s u v a b) :
    (∫ t in a..b, lineFee r s u v t) ≤ potential (r b) (s b) - potential (r a) (s a) := by
  let g := fun t => potential (r t) (s t)
  let d := fun t => partialY (2*s t) (2*r t)*(2*u t) + partialY (2*r t) (2*s t)*(2*v t)
  have z (t) (h : t∈Icc a b) : HasDerivWithinAt g (d t) (Icc a b) t := by
    exact along h (fun k hk => show 1 ≤ 2*r k by linarith [show 1/2 ≤ r k from j.x hk])
      (fun k hk => show 1 ≤ 2*s k by linarith [show 1/2 ≤ s k from j.y hk])
      ((j.dx t h).const_mul 2) ((j.dy t h).const_mul 2)
  have cr : ContinuousOn r (Icc a b) := fun t h => (j.dx t h).continuousWithinAt
  have cs : ContinuousOn s (Icc a b) := fun t h => (j.dy t h).continuousWithinAt
  have c : ContinuousOn (lineFee r s u v) (Icc a b) := by
    have m : ∀ t ∈ Icc a b, (r t+s t)^2 ≠ 0 :=
      fun t ht => pow_ne_zero 2 (by linarith [show 1/2 ≤ r t from j.x ht,show 1/2 ≤ s t from j.y ht])
    exact (((cont_G.comp_continuousOn (continuousOn_const.mul cs)).div
      ((cr.add cs).pow 2) m).mul j.cu).add
      (((cont_G.comp_continuousOn (continuousOn_const.mul cr)).div ((cr.add cs).pow 2) m).mul j.cv)
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g:=g) (g':=d) j.order
    (fun t ht => (z t ht).continuousWithinAt) _
    (c.integrableOn_Icc)
  · intro t ht
    have hr := j.x (Ioo_subset_Icc_self ht)
    have hs := j.y (Ioo_subset_Icc_self ht)
    have l := mul_le_mul_of_nonneg_right (partial_original hs hr).2.2 (j.pos t ht).1
    have k := mul_le_mul_of_nonneg_right (partial_original hr hs).2.2 (j.pos t ht).2
    rw [add_comm (s t) (r t)] at l
    unfold lineFee d
    linarith
  intro t ht
  exact ((z t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt

inductive Piecewise : ℝ → ℝ → ℝ → Prop
  | start : Piecewise (1/2) (1/2) 0
  | append {r s u v a b w} (p : Piecewise (r a) (s a) w) (j : Segment r s u v a b) :
      Piecewise (r b) (s b) (w + ∫ t in a..b, lineFee r s u v t)

theorem Piecewise.bound {r s w} (p : Piecewise r s w) : w ≤ potential r s := by
  induction p with
  | start => norm_num [potential,V_diag]
  | append _ j ih => linarith [segment_bound j]

#print axioms along
#print axioms segment_bound
#print axioms Piecewise.bound
end
end ReadOnce
