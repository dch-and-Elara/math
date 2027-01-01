import Article.Sharp

namespace ReadOnce
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 840000

/-- Coordinates in the scale of the paper. -/
def exposed {A : Cube} (f : Func A) (i : A.I) : Point :=
  (avg f/inf f i,(1-avg f)/inf f i,ratio f i)
def surface (r s : ℝ) := P (2*r) (2*s)
def triples : Set Point := {p | ∃ (A : Cube) (f : Func A) (i : A.I),
  Read f ∧ 0 < inf f i ∧ exposed f i = p}
def binaryTriples : Set Point := {p | ∃ (A : Cube) (f : Func A) (i : A.I),
  AndOr f ∧ 0 < inf f i ∧ exposed f i = p}
def finish (p : Point) : Point := (p.1/2,p.2.1/2,p.2.2+terminal p.1 p.2.1)
def feasible : Set Point := {p | 1/2 ≤ p.1 ∧ 1/2 ≤ p.2.1}

theorem finish_actual : MapsTo finish actual binaryTriples := by
  rintro _ ⟨A,f,i,h,t,rfl⟩
  refine ⟨A,f,i,h,t,?_⟩
  simp only [exposed,finish,state,terminal_eq t,Prod.mk.injEq,and_true]
  unfold xcoord ycoord
  constructor <;> ring

theorem exact_approx {r s : ℝ} (hr : 1/2 ≤ r) (hs : 1/2 ≤ s) :
    (r,s,surface r s) ∈ closure binaryTriples := by
  have m := reachable (show 1 ≤ 2*r by linarith) (show 1 ≤ 2*s by linarith)
  have h : ContinuousAt finish (2*r,2*s,V (2*r) (2*s)) := by
    have e : 2*r + 2*s ≠ 0 := by linarith
    unfold finish terminal time
    fun_prop (disch:=simp)
  have a := h.continuousWithinAt.mem_closure m finish_actual
  simpa [finish,P,surface] using a

theorem closed_region : IsClosed {p : Point | p ∈ feasible ∧ p.2.2 ≤ surface p.1 p.2.1} := by
  have hc : IsClosed feasible :=
    (isClosed_le continuous_const (continuous_fst (X:=ℝ) (Y:=ℝ × ℝ))).inter
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd))
  have t : ContinuousOn (fun p : Point => time (2*p.1) (2*p.2.1)) feasible := by
    refine (continuousOn_const (c:=(2:ℝ))).div (show ContinuousOn (fun p : Point => 2*p.1 + 2*p.2.1) feasible by fun_prop) ?_
    intro p hp
    have a : 1/2 ≤ p.1 := hp.1
    have b : 1/2 ≤ p.2.1 := hp.2
    linarith
  have l : ContinuousOn (fun p : Point => tailBound (min (2*p.1) (2*p.2.1))) feasible := by
    refine cont_tail.comp (show ContinuousOn (fun p : Point => min (2*p.1) (2*p.2.1)) feasible by fun_prop) ?_
    rintro p ⟨hp,hq⟩
    exact mem_Ici.mpr (le_min (by linarith) (by linarith))
  apply hc.isClosed_le (by fun_prop)
  exact (l.sub (t.mul (by fun_prop : ContinuousOn
    (fun p : Point => G (min (2*p.1) (2*p.2.1))) feasible))).add
    (t.mul (by fun_prop : ContinuousOn (fun p : Point => G ((2*p.1-2*p.2.1)/2)) feasible))

theorem upper_closure : closure triples ⊆
    {p : Point | p ∈ feasible ∧ p.2.2 ≤ surface p.1 p.2.1} := by
  apply closure_minimal _ closed_region
  rintro _ ⟨A,f,i,h,t,rfl⟩
  obtain ⟨a,b⟩ := domain h t
  have he := envelope h i t
  simp only [xcoord,ycoord,mul_div_assoc] at a b he
  change (1/2 ≤ avg f / inf f i ∧ 1/2 ≤ (1-avg f) / inf f i) ∧ _
  exact ⟨⟨by linarith,by linarith⟩,he⟩

theorem binary_subset : binaryTriples ⊆ triples := by
  rintro _ ⟨A,f,i,h,t,rfl⟩
  exact ⟨A,f,i,h.read,t,rfl⟩

theorem exact_surface {r s : ℝ} (hr : 1/2 ≤ r) (hs : 1/2 ≤ s) :
    IsGreatest {z | (r,s,z) ∈ closure triples} (surface r s) ∧
    ∃ p : ℕ → Point, (∀ j, p j ∈ binaryTriples) ∧ Tendsto p atTop (𝓝 (r,s,surface r s)) := by
  have m := exact_approx hr hs
  exact ⟨⟨closure_mono binary_subset m,fun _ h => (upper_closure h).2⟩,
    mem_closure_iff_seq_limit.mp m⟩

def ratios : Set ℝ := {d | ∃ (A : Cube) (f : Func A) (i : A.I), Read f ∧ 0 < inf f i ∧ ratio f i = d}
def pureRatios : Set ℝ := {d | ∃ (A : Cube) (f : Func A) (i : A.I), AndOr f ∧ 0 < inf f i ∧ ratio f i = d}

theorem strict {z : ℝ} (m : z ∈ ratios) : z < cap := by
  obtain ⟨_,_,_,h,t,rfl⟩ := m
  exact strict_upper h _ t

theorem pure_subset : pureRatios ⊆ ratios := by
  rintro _ ⟨_,_,_,h,t,rfl⟩
  exact ⟨_,_,_,h.read,t,rfl⟩

theorem best {S : Set ℝ} (lo : pureRatios ⊆ S) (hi : S ⊆ ratios) : IsLUB S (Real.pi^2/2) := by
  refine ⟨fun _ h => (strict (hi h)).le,fun d hd => le_of_tendsto diag_limit ?_⟩
  have c : d ∈ upperBounds (closure S) := by rw [upperBounds_closure];exact hd
  have h : MapsTo (fun p : Point => p.2.2) binaryTriples S := by
    rintro _ ⟨A,f,i,e,t,rfl⟩
    exact lo ⟨A,f,i,e,t,rfl⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have e := exact_approx (show 1/2 ≤ x/2 by linarith) (show 1/2 ≤ x/2 by linarith)
  have m := (show Continuous (fun p : Point => p.2.2) by fun_prop).continuousWithinAt.mem_closure e h
  have a := c m
  simpa [surface,P_diag,show 2*(x/2)=x by ring] using a

theorem sharp_constant :
    IsLUB ratios (Real.pi^2/2) ∧ IsLUB pureRatios (Real.pi^2/2) ∧ Real.pi^2/2 ∉ ratios :=
  ⟨best pure_subset Subset.rfl,best Subset.rfl pure_subset,fun h => (lt_irrefl _) (strict h)⟩

#print axioms sharp_constant
#print axioms exact_surface
end
end ReadOnce
