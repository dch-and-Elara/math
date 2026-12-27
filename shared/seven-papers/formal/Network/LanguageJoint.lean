import Network.FormatDefinability

namespace Network.Language
open Set
noncomputable section
variable {s n m : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G) (D : FormatDefinability)

abbrev Space (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  FormatGraphSpace (d:=d) (b:=b) G L

abbrev Data (d : Fin s → ℕ) (b : Fin n → ℕ) (m : ℕ) :=
  Block m × ((i : Fin s) → Space G L d b i)

variable (f : Block m → Analog G d b)

def Fixed : Prop :=
  ∀ v, L.origin v = none →
    D.Map (fun z : Block m × Inputs G (fun i => Block (d i)) (fun i => Block (outputDim G d b i)) v =>
      f z.1 v z.2)

theorem joint_run (h : Fixed G L D f) (v : Fin n) :
    D.Map (fun z : Data G L d b m => formatGraphRun G L (f z.1) z.2 v) := by
  by_cases hv : L.origin v = none
  · have e (z : Data G L d b m) :
        formatGraphRun G L (f z.1) z.2 v =
          f z.1 v (fun i => (z.2 i).1,fun w => formatGraphRun G L (f z.1) z.2 w) := by
      rw [formatGraphRun,dite_eq_left hv]
    simp only [e]
    exact D.comp (D.pair D.fst (D.pair
      (D.tuple fun i : G.raw v => D.comp (D.comp D.snd (D.eval i.val)) D.fst)
      (D.tuple fun w : G.incoming v => joint_run h w.val))) (h v hv)
  · let j := Option.ne_none_iff_exists'.mp hv
    have e (z : Data G L d b m) :
        formatGraphRun G L (f z.1) z.2 v = (z.2 j.choose).2 ⟨v,j.choose_spec⟩ := by
      rw [formatGraphRun,dite_eq_right hv]
    simp only [e]
    exact D.comp (D.comp (D.comp D.snd (D.eval j.choose)) D.snd)
      (D.eval (⟨v,j.choose_spec⟩ : Slots G L j.choose))
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem joint_relation (h : Fixed G L D f) :
    D.Rel {z : Data G L d b m | z.2 ∈ formatRelation G L (f z.1)} := by
  let A (v : Fin n) : Set (Data G L d b m) :=
    {z | ∀ i (he : G.demand v = some i),
      formatGraphRun G L (f z.1) z.2 v = wanted G he (fun j => (z.2 j).1)}
  have hA (v : Fin n) : D.Rel (A v) := by
    cases he : G.demand v with
    | none =>
      have e : A v = univ := by ext z; simp [A,he]
      rw [e]
      exact D.univ
    | some i =>
      have e : A v = {z | formatGraphRun G L (f z.1) z.2 v =
          wanted G he (fun j => (z.2 j).1)} := by
        ext z
        refine ⟨fun hz => hz i he,?_⟩
        intro hz j hj
        have hij := Option.some.inj (he.symm.trans hj)
        subst j
        exact hz
      rw [e]
      apply D.equal (joint_run G L D f h v)
      exact D.tuple fun k => D.comp (D.comp (D.comp D.snd (D.eval i)) D.fst)
        (D.eval (Fin.cast (by simp [outputDim,he]) k : Fin (d i)))
  have e : {z : Data G L d b m | z.2 ∈ formatRelation G L (f z.1)} = ⋂ v, A v := by
    ext z
    simp only [formatRelation,A,mem_iInter,mem_ofPred_eq,formatGraphRun_eq]
  rw [e]
  exact D.all A hA

end
#print axioms joint_relation
end Network.Language
