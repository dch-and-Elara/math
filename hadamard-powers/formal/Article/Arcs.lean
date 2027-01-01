import Article.Bipartite

/-! The topology here is that of the labelled matrix space. The two branches
are parametrized by the real part of the phase, with continuous inverse given
by a single entry divided by its value in the base matrix. -/
namespace PhasePowers.Four
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

abbrev M := Mat Ix
abbrev base := (none : Ix)
def realLocus : Set M := {H | Solution 2 base H ∧ ∀ i j, (H i j).im = 0}

theorem real_iff {z : ℂ} (hz : On z) : z.im = 0 ↔ z^2 = 1 := by
  constructor
  · intro h
    have e := Complex.sq_norm_sub_sq_im z
    rw [hz.norm,h] at e
    have t : z.re ^ 2 = 1 := by linarith
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,h]; nlinarith
  intro e
  rcases sq_eq_one_iff.mp e with rfl|rfl <;> simp

theorem real_eq : realLocus = seeds 2 base := by
  ext H
  change (Solution 2 base H ∧ ∀ i j, (H i j).im = 0) ↔ Seed 2 2 base H
  rw [seed_criterion (by decide) num le_rfl]
  exact and_congr_right fun h => forall_congr' fun i => forall_congr' fun j =>
    real_iff (h.1.on i j)

def bend (b : Bool) (x : ℝ) : ℂ :=
  if b then (x : ℂ) + Complex.I * Real.sqrt (1 - x^2)
       else (x : ℂ) - Complex.I * Real.sqrt (1 - x^2)

@[simp] theorem bend_re (b x) : (bend b x).re = x := by
  cases b <;> simp [bend]

theorem bend_on (b : Bool) {x : ℝ} (h : x ∈ Set.Icc (-1 : ℝ) 1) :
    On (bend b x) := by
  have k : ‖x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr h
  have r : Complex.normSq (bend b x) = 1 := by
    cases b
    · exact Complex.normSq_ofReal_sub_I_mul_sqrt_one_sub k
    · exact Complex.normSq_ofReal_add_I_mul_sqrt_one_sub k
  rw [Complex.normSq_eq_norm_sq] at r
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using r)

theorem bend_sign (b : Bool) {x : ℝ} (h : x ∈ Set.Ioo (-1 : ℝ) 1) :
    if b then 0 < (bend b x).im else (bend b x).im < 0 := by
  have r := Real.sqrt_pos.mpr (show 0 < 1 - x^2 by nlinarith [h.1,h.2])
  cases b <;> simp [bend,r]

theorem bend_exhaust {z : ℂ} (h : On z) (nz : z.im ≠ 0) :
    z.re ∈ Set.Ioo (-1 : ℝ) 1 ∧ (bend true z.re = z ∨ bend false z.re = z) := by
  have k := Complex.sq_norm_sub_sq_re z
  rw [h.norm,one_pow] at k
  have e := sq_pos_of_ne_zero nz
  refine ⟨⟨by nlinarith,by nlinarith⟩,?_⟩
  rcases lt_or_gt_of_ne nz with m|m
  · right; exact Complex.ext (bend_re ..) (by simp [bend,k,Real.sqrt_sq_eq_abs,abs_of_neg m])
  left; exact Complex.ext (bend_re ..) (by simp [bend,k,Real.sqrt_sq_eq_abs,abs_of_pos m])

def branch (a : Mark Ix) (b : Bool) (x : ℝ) : M :=
  twist a.1 a.2.1 a.2.2 (bend b x)
def halfArc (a : Mark Ix) (b : Bool) := branch a b '' Set.Ioo (-1 : ℝ) 1

theorem branch_cont (a b) : Continuous (branch a b) := by
  have h : Continuous (bend b) := by
    cases b <;> unfold bend <;> simp <;> fun_prop
  exact (twist_cont a.1 a.2.1 a.2.2).comp h

variable {a : Mark Ix} {C : Set M}

theorem ratio_entry (ha : a ∈ marks 2 base) :
    ∃ i j, ∀ z : ℂ, twist a.1 a.2.1 a.2.2 z i j / a.1 i j = z := by
  obtain ⟨i,hi,j,hj⟩ := ha.2.1.hit (by decide)
  exact ⟨i,j,fun z => by rw [twist,ite_eq_left ⟨hi,hj⟩,mul_div_cancel_left₀ _ (ha.1.torus.on i j).nz]⟩

theorem branch_embedding (ha : a ∈ marks 2 base) (b : Bool) :
    Topology.IsEmbedding (branch a b) := by
  obtain ⟨i,j,e⟩ := ratio_entry ha
  have t : Function.LeftInverse (fun H : M => (H i j / a.1 i j).re) (branch a b) :=
    fun x => by simp only [branch,e,bend_re]
  exact t.isEmbedding (by fun_prop) (branch_cont a b)

theorem ends (ha : a ∈ marks 2 base) :
    (family a ∩ realLocus) = {a.1, twist a.1 a.2.1 a.2.2 (-1)} ∧
    a.1 ≠ twist a.1 a.2.1 a.2.2 (-1) ∧
    ∀ b, branch a b (-1) = twist a.1 a.2.1 a.2.2 (-1) ∧ branch a b 1 = a.1 := by
  rw [real_eq]
  refine ⟨?_,?_,by intro b;cases b <;> simp [branch,bend]⟩
  · ext H
    constructor
    · rintro ⟨⟨z,h,rfl⟩,s⟩
      rcases sq_eq_one_iff.mp ((ha.1.point (by decide) num ha.2 h).mp s) with rfl|rfl <;> simp
    intro m
    rcases Set.mem_insert_iff.mp m with rfl|m
    · exact ⟨base_mem _ _ _,ha.1⟩
    rw [Set.mem_singleton_iff] at m
    subst H
    have v : On (-1) := by simp [On]
    exact ⟨⟨_,v,rfl⟩,(ha.1.point (by decide) num ha.2 v).mpr (by norm_num)⟩
  intro e
  have t := twist_inj ha.1.torus.on ha.2.1 (by decide) ((twist_one _ _ _).trans e)
  norm_num at t

def pieces (X : Set M) : Set (Set M) := connectedComponentIn X '' X

theorem split_open {X A B : Set M} (f : M → ℝ) (cf : Continuous f)
    (e : X = A ∪ B) (p : ∀ H ∈ A, 0 < f H) (n : ∀ H ∈ B, f H < 0)
    (a1 : IsConnected A) (a2 : IsConnected B) :
    pieces X = {A,B} ∧ A ≠ B := by
  have one {U V : Set M} (k : X = U ∪ V) (g : M → ℝ) (cg : Continuous g)
      (pos : ∀ H ∈ U, 0 < g H) (neg : ∀ H ∈ V, g H < 0)
      (conn : IsConnected U) (x) (hx : x ∈ U) : connectedComponentIn X x = U := by
    have sub : U ⊆ X := by rw [k]; exact Set.subset_union_left
    have s := connectedComponentIn_subset X x
    have cover : connectedComponentIn X x ⊆ U ∪ V := s.trans k.subset
    refine Set.Subset.antisymm ?_ (conn.2.subset_connectedComponentIn hx sub)
    intro y hy
    refine (cover hy).resolve_right fun hy' => ?_
    obtain ⟨z,hz,l,r⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
      {u | 0 ≤ g u} {u | g u ≤ 0} (isClosed_le continuous_const cg) (isClosed_le cg continuous_const)
      (fun u _ => le_total (0 : ℝ) (g u)) ⟨x,mem_connectedComponentIn (sub hx),(pos x hx).le⟩
      ⟨y,hy,(neg y hy').le⟩
    rcases cover hz with h|h
    · exact (pos z h).not_ge r
    exact (neg z h).not_ge l
  have h := one e f cf p n a1
  have j := one (e.trans (Set.union_comm _ _)) (fun u => -f u) cf.neg
    (fun u hu => neg_pos.mpr (n u hu)) (fun u hu => neg_neg_of_pos (p u hu)) a2
  have u : A ⊆ X := by rw [e]; exact Set.subset_union_left
  have v : B ⊆ X := by rw [e]; exact Set.subset_union_right
  obtain ⟨x,hx⟩ := a1.1
  obtain ⟨y,hy⟩ := a2.1
  refine ⟨?_,fun d => (p x hx).not_ge (n x (d ▸ hx)).le⟩
  ext Z
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [e] at hz
    rcases hz with l|r
    · simp [h z l]
    simp [j z r]
  intro m
  rcases Set.mem_insert_iff.mp m with rfl|m
  · exact ⟨x,u hx,h x hx⟩
  exact ⟨y,v hy,(j y hy).trans (Set.mem_singleton_iff.mp m).symm⟩

theorem two_arcs (ha : a ∈ marks 2 base) :
    pieces (family a \ realLocus) = {halfArc a true,halfArc a false} ∧
    halfArc a true ≠ halfArc a false := by
  obtain ⟨i,j,e⟩ := ratio_entry ha
  have h (b) : halfArc a b ⊆ family a \ realLocus := by
    rintro H ⟨x,hx,rfl⟩
    have o := bend_on b (Set.Ioo_subset_Icc_self hx)
    refine ⟨⟨_,o,rfl⟩,?_⟩
    rw [real_eq]
    intro m
    have k := (real_iff o).mpr ((ha.1.point (by decide) num ha.2 o).mp m)
    have r := bend_sign b hx
    split at r <;> linarith
  apply split_open (fun H => (H i j/a.1 i j).im) (by fun_prop)
  · refine Set.Subset.antisymm ?_ (Set.union_subset (h _) (h _))
    rintro H ⟨⟨z,hz,rfl⟩,d⟩
    rw [real_eq] at d
    have v : z.im ≠ 0 := mt (fun k => (ha.1.point (by decide) num ha.2 hz).mpr
      ((real_iff hz).mp k)) d
    obtain ⟨w,k|k⟩ := bend_exhaust hz v
    · exact Or.inl ⟨_,w,by rw [branch,k]⟩
    exact Or.inr ⟨_,w,by rw [branch,k]⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [branch,e]
    exact bend_sign true hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [branch,e]
    exact bend_sign false hx
  all_goals exact (isConnected_Ioo (by norm_num : (-1:ℝ)<1)).image _ (branch_cont _ _).continuousOn

theorem arc_count (h : C ∈ circles 2 base) : (pieces (C \ realLocus)).ncard = 2 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact (congrArg Set.ncard (two_arcs ha).1).trans (Set.ncard_pair (two_arcs ha).2)


/-- Components cannot pass from one circle to another away from the six
real solutions.  The argument uses a finite union of compact circles. -/
def nonreal : Set M := locus 2 base \ realLocus

theorem on_circle (hc : C ∈ circles 2 base) {H : M} (h : H ∈ C) :
    H ∈ locus 2 base := by
  obtain ⟨a,m,rfl⟩ := hc
  obtain ⟨z,u,rfl⟩ := h
  exact m.1.twisted m.2 u

theorem closed_circle (hc : C ∈ circles 2 base) : IsClosed C := by
  obtain ⟨a,_,rfl⟩ := hc
  exact (compact_orbit a.1 a.2.1 a.2.2).isClosed

theorem covers {H : M} (h : H ∈ nonreal) :
    ∃ C ∈ circles 2 base, H ∈ C := by
  obtain ⟨s,n⟩ := h
  rw [real_eq] at n
  rcases (classification (by decide) num).mp s with b|⟨K,R,S,k,t,l⟩
  · exact (n b).elim
  exact ⟨_,⟨(K,R,S),⟨k,t⟩,rfl⟩,l⟩

theorem unique_circle {D : Set M} (hc : C ∈ circles 2 base) (hd : D ∈ circles 2 base)
    {H : M} (m : H ∈ C) (n : H ∈ D) (nr : H ∉ realLocus) : C=D := by
  obtain ⟨⟨K,R,S⟩,u,rfl⟩ := hc
  obtain ⟨⟨L,T,U⟩,v,rfl⟩ := hd
  rw [real_eq] at nr
  obtain ⟨rfl,rfl⟩ := intersect_seed (by decide) num u.1 u.2 v.1 v.2 m n nr
  exact (Orbit.same m).symm.trans (Orbit.same n)

theorem local_piece (hc : C ∈ circles 2 base) {H : M} (h : H ∈ C \ realLocus) :
    connectedComponentIn nonreal H = connectedComponentIn (C \ realLocus) H := by
  have hx : H ∈ nonreal := ⟨on_circle hc h.1,h.2⟩
  have sub : C \ realLocus ⊆ nonreal := fun _ u => ⟨on_circle hc u.1,u.2⟩
  let T := circles 2 base \ {C}
  let B := ⋃ D ∈ T, D
  have closed : IsClosed B := ((finite_circles (by decide : 0<2) base).sdiff (t:={C})).isClosed_biUnion
    fun _ d => closed_circle d.1
  have inc : connectedComponentIn nonreal H ⊆ C ∪ B := by
    intro x t
    obtain ⟨D,d,e⟩ := covers (connectedComponentIn_subset _ _ t)
    by_cases l : D=C
    · exact Or.inl (l ▸ e)
    exact Or.inr (Set.mem_biUnion ⟨d,l⟩ e)
  apply Set.Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
    intro x t
    refine ⟨(inc t).resolve_right ?_,(connectedComponentIn_subset _ _ t).2⟩
    intro p
    obtain ⟨y,w,l,r⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
      C B (closed_circle hc) closed inc ⟨H,mem_connectedComponentIn hx,h.1⟩ ⟨x,t,p⟩
    obtain ⟨D,d,j⟩ := Set.mem_iUnion₂.mp r
    exact d.2 (unique_circle d.1 hc j l (connectedComponentIn_subset _ _ w).2)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h)
    ((connectedComponentIn_subset _ _).trans sub)

theorem all_arcs : (pieces nonreal).ncard = 18 := by
  let g (C : Set M) := pieces (C \ realLocus)
  have d : (circles 2 base).PairwiseDisjoint g := by
    intro C hc D hd ne
    apply Set.disjoint_left.mpr
    rintro Z ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have j := mem_connectedComponentIn hx
    rw [←e] at j
    exact ne (unique_circle hc hd hx.1 (connectedComponentIn_subset _ _ j).1 hx.2)
  have k : pieces nonreal = ⋃ C ∈ circles 2 base, g C := by
    ext Z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨C,c,h⟩ := covers hx
      have e : x ∈ C \ realLocus := ⟨h,hx.2⟩
      exact Set.mem_iUnion₂.mpr ⟨C,c,x,e,(local_piece c e).symm⟩
    intro t
    obtain ⟨C,c,x,h,rfl⟩ := Set.mem_iUnion₂.mp t
    exact ⟨x,⟨on_circle c h.1,h.2⟩,local_piece c h⟩
  have fin := finite_circles (by decide : 0<2) base
  have fg : ∀ C ∈ circles 2 base, (g C).Finite := by
    intro C c
    obtain ⟨a,m,rfl⟩ := c
    unfold g
    rw [(two_arcs m).1]
    exact Set.toFinite _
  rw [k, fin.ncard_biUnion fg d, finsum_mem_eq_finite_toFinset_sum _ fin,
    Finset.sum_congr rfl (g:=fun _ => (2:ℕ)) (fun i hi => arc_count (fin.mem_toFinset.mp hi)),
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ fin, nine]

#print axioms all_arcs
end
end PhasePowers.Four

