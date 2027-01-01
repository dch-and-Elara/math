import Article.Integer

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable [NeZero q] {A : ArrayZ q I}
theorem integer_seed (A : ArrayZ q I) : Seed q m o (chars A) ↔ seedZ m o A := by
  have k : ∀ z : ZMod q,ZMod.stdAddChar z=1 ↔ z=0 := by
    intro z
    rw [←(ZMod.stdAddChar (N:=q)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff]
  constructor
  · intro r
    exact ⟨fun j => (k _).mp (r.torus.row j),fun i => (k _).mp (r.torus.col i),
      fun i h d => (integer_count _ _ _ _ _).mp (r.balanced _ _ d)⟩
  rintro ⟨u,w,y⟩
  exact ⟨⟨fun i j => root_unit (Nat.pos_of_ne_zero (NeZero.ne _)) On.one (nth _),
    fun j => (k _).mpr (u j),fun i => (k _).mpr (w i)⟩,fun i j => nth _,
    fun i h t => (integer_count _ _ _ _ _).mpr (y i h t)⟩

omit [Fintype I] in
theorem integer_rect (A : ArrayZ q I) :
    Admissible q o (chars A) R S ↔ rectZ o A R S := by
  refine ⟨fun t => ⟨t.1.Rsize,t.1.Ssize,t.1.first,t.1.initial,
    fun i k h r => (integer_count _ _ _ _ _).mp (t.2 i k h r)⟩,?_⟩
  rintro ⟨i,j,r,t,k⟩
  exact ⟨⟨i,j,r,t⟩,fun a b c d => (integer_count _ _ _ _ _).mpr (k a b c d)⟩

omit [Fintype I] in
theorem integer_graph (A : ArrayZ q I) : graph (chars A)=graphZ A := by
  ext i j
  simp only [graph,graphZ,chars,←AddChar.map_add_eq_mul,ZMod.injective_stdAddChar.eq_iff]

theorem to_integer (k : Seed q m o K) : ∃ A : ArrayZ q I,chars A=K ∧ seedZ m o A := by
  choose A g using fun i j => root_code _ (k.powers i j)
  have d : chars A=K := funext fun i => funext (g i)
  exact ⟨A,d,(integer_seed A).mp (by rwa [d])⟩

variable [DecidableEq I]
theorem integer_pass (A : ArrayZ q I) : passesZ o A = true ↔ Pass q o (chars A) := by
  have u : count (chars A)=componentsZ A := by
    unfold count Component componentsZ
    rw [integer_graph,Nat.card_eq_fintype_card]
  simp only [passesZ,decide_eq_true_eq,Pass,u,integer_rect]

theorem pass_all : allZ q o=true ↔ AllPass q o := by
  rw [allZ,decide_eq_true_eq]
  constructor
  · intro u K h
    obtain ⟨A,rfl,a⟩ := to_integer h
    exact (integer_pass _).mp (u _ a)
  exact fun d A a => (integer_pass _).mpr (d _ ((integer_seed _).mpr a))

theorem detect (a : 2≤q) (n : Fintype.card I=2*q) :
    existsZ q o=true ↔ (locus q o).Nonempty := by
  rw [existsZ,decide_eq_true_eq]
  constructor
  · rintro ⟨A,d⟩;exact ⟨_,((integer_seed _).mpr d).exact⟩
  rintro ⟨H,h⟩
  have b : ∃ K,Seed q 2 o K := by
    rcases (classification a n).mp h with k|⟨K,_,_,k,_⟩ <;> exact ⟨_,k⟩
  obtain ⟨_,k⟩ := b
  obtain ⟨A,_,d⟩ := to_integer k
  exact ⟨A,d⟩

theorem algorithm (a : 2≤q) (n : Fintype.card I=2*q) (e : existsZ q o=true) :
    IsGreatest (rates q o) (if allZ q o then 1 else 1/2) := by
  have r := sharp a n ((detect a n).mp e)
  split
  next h => exact r.1 (pass_all.mp h)
  next h => exact r.2 (mt pass_all.mpr h)
#print axioms algorithm

end
end PhasePowers
