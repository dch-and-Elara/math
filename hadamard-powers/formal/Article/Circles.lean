import Article.Orbits

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

omit [Fintype I] in
theorem twist_cont (K : Mat I) (R S : Finset I) : Continuous (twist K R S) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases t : i∈R ∧ j∈S
  · simp only [twist,ite_eq_left t];fun_prop
  simp only [twist,ite_eq_right t];fun_prop

abbrev Circle := Metric.sphere (0:ℂ) 1

omit [Fintype I] in
theorem embedded (h : Cells K) (s : Shape q o R S) (p : 0<q) :
    Topology.IsClosedEmbedding (fun z : Circle => twist K R S z.val) :=
  ((twist_cont K R S).comp continuous_subtypeVal).isClosedEmbedding
    ((twist_inj h s p).comp Subtype.val_injective)

omit [Fintype I] in
theorem compact_orbit (K : Mat I) (R S : Finset I) : IsCompact (Orbit K R S) := by
  have d : {x : ℂ | On x}=Circle := by ext;simp [Circle,On]
  change IsCompact (twist K R S '' {x : ℂ | On x})
  rw [d];exact (isCompact_sphere _ _).image (twist_cont K R S)

theorem Seed.shift (_k : Seed q 2 o K) (t : Admissible q o K R S) (p : 0<q)
    (z1 : z^q=1) : Admissible q o (twist K R S z) R S := by
  have b := (root_unit p On.one z1).nz
  refine ⟨t.1,?_⟩
  intro i u j v
  have a := t.2 i u j v
  have e (x) (h : x∈S) :
      quot (twist K R S z i) (twist K R S z j) x = z*quot (K i) (K j) x := by
    rw [cross_quot u v,ite_eq_left h]
  constructor
  · intro x h;rw [e x h,mul_pow,z1,a.1 x h,one_mul]
  intro y hy
  have g := a.2 (y/z) (by rw [div_pow,hy,z1,div_one])
  refine Eq.trans ?_ g
  congr 1
  apply filter_congr
  intro x h
  rw [e x h,eq_div_iff b,mul_comm]

abbrev Mark (I : Type) := Mat I × Finset I × Finset I
def marks (q : ℕ) (o : I) := {a : Mark I | Seed q 2 o a.1 ∧ Admissible q o a.1 a.2.1 a.2.2}
def seeds (q : ℕ) (o : I) := {K | Seed q 2 o K}
def family (a : Mark I) := Orbit a.1 a.2.1 a.2.2
def circles (q : ℕ) (o : I) := family '' marks q o

theorem finite_seeds (a : 0<q) (o : I) : (seeds q o).Finite := by
  apply (Set.Finite.pi (fun _ : I => Set.Finite.pi
    (fun _ : I => (roots q).finite_toSet))).subset
  exact fun K h i _ j _ => (root_iff a).mpr (h.powers i j)

theorem finite_marks (a : 0<q) (o : I) : (marks q o).Finite :=
  ((finite_seeds a o).prod (Set.finite_univ (α:=Finset I × Finset I))).subset
    (fun _ h => ⟨h.1,Set.mem_univ _⟩)

theorem finite_circles (a : 0<q) (o : I) : (circles q o).Finite :=
  (finite_marks a o).image _

theorem finite_union (a : 2≤q) (n : Fintype.card I=2*q) (o : I) :
    locus q o=seeds q o ∪ ⋃ b∈marks q o,family b := by
  ext H
  rw [Set.mem_union,Set.mem_iUnion]
  change Solution q o H ↔ _
  rw [classification a n]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨K,R,S,k,t,b⟩
    exact ⟨(K,R,S),Set.mem_iUnion.mpr ⟨⟨k,t⟩,b⟩⟩
  rintro ⟨⟨K,R,S⟩,u⟩
  obtain ⟨e,g⟩ := Set.mem_iUnion.mp u
  exact ⟨K,R,S,e.1,e.2,g⟩

end
end PhasePowers
