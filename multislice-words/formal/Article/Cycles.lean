import Article.DesignBuild

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

abbrev Lists (I B : Type) := I → B → Prop
def Allowed (A : Lists I B) (S : Finset (Word I B)) :=
  ∀ x∈S, ∀ i, A i (x i)

def Route (A : Lists I B) (x : Word I B) (U : Finset I) :=
  U.Nonempty ∧ ∃ y : Word I B, content U x = content U y ∧
    ∀ i∈U, x i≠y i ∧ A i (y i)

def Cycle (A : Lists I B) (x : Word I B) (U : Finset I) :=
  ∃ σ : Perm I, σ.IsCycle ∧ U=σ.supportFinset ∧ ∀ i∈U, x i≠x (σ i) ∧ A i (x (σ i))

variable {A : Lists I B} {U : Finset I}
omit [Fintype B] [Fintype I] in
theorem matching_perm (h : content U x = content U y) :
    ∃ σ : Perm I, (∀ i, i∉U → σ i=i) ∧ ∀ i∈U, x (σ i)=y i := by
  let z := fun i => if i∈U then y i else x i
  have eq : content U x = content U z := by
    rw [h];funext b
    exact sum_congr rfl (fun i hi => by simp [z,hi])
  let P := fun w : Word I B => ∃ σ : Perm I, (∀ i, i∉U → σ i=i) ∧ w=x ∘ σ
  have t : P z := by
    apply exchange_chain eq (fun i hi => by simp [z,hi]) P
    · exact ⟨1,fun _ _ => rfl,rfl⟩
    rintro _ ⟨σ,k,rfl⟩ i hi j hj _
    refine ⟨σ * swap i j,fun l hl => ?_,rfl⟩
    have g : l≠i := fun a => hl (a.symm ▸ hi)
    have p : l≠j := fun a => hl (a.symm ▸ hj)
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne g p,k _ hl]
  obtain ⟨σ,g,l⟩ := t
  exact ⟨σ,g,fun i hi => (congrFun l i).symm.trans (ite_eq_left hi)⟩

omit [Fintype B] in
theorem Route.cycle (h : Route A x U) : ∃ W⊆U, Cycle A x W := by
  obtain ⟨⟨i,m⟩,y,e,f⟩ := h
  obtain ⟨σ,k,r⟩ := matching_perm e
  have g : σ i≠i := by
    intro d
    have t := r i m;rw [d] at t
    exact (f i m).1 t
  let τ := σ.cycleOf i
  have l (j) (hj : j∈τ.supportFinset) : j∈U ∧ τ j=σ j := by
    have n := Perm.mem_supportFinset_iff.mp hj
    have e : τ j=σ j := by unfold τ at *;rw [Perm.cycleOf_apply] at n ⊢;split at n <;> simp_all
    exact ⟨by by_contra b;exact n (e.trans (k _ b)),e⟩
  refine ⟨τ.supportFinset,fun j hj => (l j hj).1,τ,σ.isCycle_cycleOf g,rfl,fun j hj => ?_⟩
  rw [(l j hj).2,r _ (l j hj).1]
  exact f _ (l j hj).1

omit [Fintype B] in
theorem Cycle.route (h : Cycle A x U) : Route A x U := by
  obtain ⟨σ,g,rfl,t⟩ := h
  refine ⟨card_pos.mp (lt_of_lt_of_le (by decide : 0<2) g.two_le_card_supportFinset),x ∘ σ,?_,t⟩
  funext b
  exact (σ.sum_comp _ (fun i => if x i=b then 1 else 0)
    (fun _ h => Perm.mem_supportFinset_iff.mpr h)).symm



end
end Multislice
