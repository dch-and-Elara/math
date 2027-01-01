import Article.Upper

namespace ReadOnce
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 200000

/-- No constants, negations or auxiliary random gates in the lower bound. -/
inductive AndOr : {A : Cube} → Func A → Prop
  | bit : AndOr bitVal
  | and {A B : Cube} {f : Func A} {g : Func B} (h : AndOr f) (j : AndOr g) : AndOr (tensor f g)
  | or {A B : Cube} {f : Func A} {g : Func B} (h : AndOr f) (j : AndOr g) : AndOr (either f g)

theorem AndOr.read {A : Cube} {f : Func A} (h : AndOr f) : Read f := by
  induction h with
  | bit => exact .leaf
  | and _ _ a b => exact a.both b
  | or _ _ a b => exact a.either b

def means : Set ℝ := {u | ∃ (A : Cube) (f : Func A), AndOr f ∧ avg f = u}
def actual : Set Point := {p | ∃ (A : Cube) (f : Func A) (i : A.I),
  AndOr f ∧ 0 < inf f i ∧ state f i = p}

theorem approx (m : ℕ) {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1) :
    ∃ a ∈ means, 0 < a ∧ a < 1 ∧ |u-a| ≤ (1/2:ℝ)^m := by
  induction m generalizing u with
  | zero =>
    refine ⟨1/2,⟨_,_,AndOr.bit,avg_leaf⟩,by norm_num,by norm_num,?_⟩
    rw [abs_le];constructor <;> linarith
  | succ m ih =>
    rw [pow_succ]
    rcases le_total u (1/2) with e|e
    · obtain ⟨a,⟨A,f,h,ha⟩,p,q,l⟩ := ih (u:=2*u) (by linarith) (by linarith)
      refine ⟨a/2,⟨_,_,h.and .bit,by rw [avg_mul,ha,avg_leaf];ring⟩,
        by linarith,by linarith,?_⟩
      rw [abs_le] at l ⊢
      constructor <;> linarith
    obtain ⟨a,⟨A,f,h,ha⟩,p,q,l⟩ := ih (u:=2*u-1) (by linarith) (by linarith)
    refine ⟨(1+a)/2,⟨_,_,h.or .bit,?_⟩,by linarith,by linarith,?_⟩
    · rw [either,avg_neg,avg_mul,avg_neg,avg_neg,ha,avg_leaf];ring
    rw [abs_le] at l ⊢
    constructor <;> linarith

def params := means ∩ Ioo (0:ℝ) 1

theorem dense_means {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1) : u ∈ closure params := by
  rw [Metric.mem_closure_iff]
  intro ε he
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨a,ha,p,q,e⟩ := approx m lo hi
  exact ⟨a,⟨ha,p,q⟩,by rw [Real.dist_eq]; exact e.trans_lt hm⟩

theorem initial : (1,1,0) ∈ actual :=
  ⟨_,_,(),AndOr.bit,zero_lt_one.trans_eq (inf_leaf ()).symm,state_leaf _⟩

def vertical (w : ℝ × Point) := move w.1 w.2
def horizontal (w : ℝ × Point) := swap (move (1-w.1) (swap w.2))

theorem vertical_real : MapsTo vertical (params ×ˢ actual) actual := by
  rintro ⟨b,p⟩ ⟨⟨⟨B,g,j,rfl⟩,a,_⟩,⟨A,f,i,h,t,rfl⟩⟩
  refine ⟨A.prod B,tensor f g,Sum.inl i,h.and j,?_,gate_left h.read j.read t a⟩
  rw [inf_left _ j.read]
  exact mul_pos t a

theorem horizontal_real : MapsTo horizontal (params ×ˢ actual) actual := by
  rintro ⟨b,p⟩ ⟨⟨⟨B,g,j,rfl⟩,_,a⟩,⟨A,f,i,h,t,rfl⟩⟩
  have n : 0 < avg (neg g) := by rw [avg_neg];exact sub_pos.mpr a
  have pos : 0 < inf (neg f) i := by rwa [inf_neg]
  refine ⟨A.prod B,either f g,Sum.inl i,h.or j,?_,?_⟩
  · exact (mul_pos pos n).trans_eq ((inf_neg (tensor (neg f) (neg g)) (Sum.inl i)).trans
      (inf_left _ j.read.flip i)).symm
  · have e := state_neg (tensor (neg f) (neg g)) (Sum.inl i)
    rw [gate_left h.read.flip j.read.flip pos n,avg_neg,state_neg] at e
    exact e

end
end ReadOnce
