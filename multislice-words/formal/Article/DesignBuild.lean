import Article.Construct

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

namespace Design
variable {J : I → Finset I} {c : G} (D : Design R K J x y c)
include D

theorem realize [Nonempty (I → P)] (small : ∀ a, μ a≤2)
    (len : R.card=size μ) (d : K.card=twos μ) (inc : K ⊆ R) (n : c≠0) :
    ∃ f : Word I B → G, Built R μ x c f ∧ supp f=K.powerset.image (choices J x y) := by
  let w := choices J x y
  let g := fun z : Finset I => ((-1:ℤ)^z.card) • c
  let f := ∑ z∈K.powerset, dot (w z) (g z)
  have base : w ∅=x := by ext; simp [w,choices,bit]
  have q : Set.InjOn w K.powerset := by
    intro a ha b hb e
    have u := mem_powerset.mp ha
    have v := mem_powerset.mp hb
    ext p
    by_cases r : p∈K
    · obtain ⟨i,_,t⟩ := D.basis p r
      have a := (D.law.reads i _ u _ v).mp (congrFun e i)
      rw [t,bit_single,bit_single] at a
      split_ifs at a <;> simp_all
    exact iff_of_false (mt (fun h => u h) r) (mt (fun h => v h) r)
  have eval (z) (h : z⊆K) : f (w z)=g z := by
    dsimp [f]
    rw [Finset.sum_apply,sum_eq_single_of_mem z (mem_powerset.mpr h)]
    · simp [dot]
    intro t ht ne
    exact ite_eq_right fun e => ne (q ht (mem_powerset.mpr h) e.symm)
  have start : f (w ∅)=c := by rw [eval _ (empty_subset _)];simp [g]
  have suppE : supp f=K.powerset.image w := by
    ext u
    rw [mem_supp,mem_image]
    constructor
    · intro a
      by_contra! k
      apply a
      simp only [f,Finset.sum_apply]
      exact sum_eq_zero fun z h => ite_eq_right (Ne.symm (k z h))
    rintro ⟨z,m,rfl⟩
    rw [eval _ (mem_powerset.mp m)]
    unfold g
    have neg (a : ℕ) : ((-1:ℤ)^a) • c ≠ 0 := by
      induction a with
      | zero => simpa
      | succ a ih => simpa [pow_succ]
    exact neg _
  let pat : Pattern R (supp f) f (twos μ) := by
    refine ⟨K,inc,d,w,J,?_,D.basis,?_,?_,start.trans_ne n⟩
    · rw [start];exact D.law
    · convert suppE using 2
    intro z h
    rw [eval z h,start]
  refine ⟨f,⟨?_,base ▸ start,?_,pat.weight.trans (two_price small).symm⟩,suppE⟩
  · have k := pat.span small len rfl (ν:=content univ x) (by exact congrArg (content univ) base)
    rwa [reconstruct] at k
  intro z hz i ni
  rw [suppE] at hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  have m : J i=∅ := not_ne_iff.mp (mt (D.localize i) ni)
  simp [w,choices,m,bit]

end Design

end
end Multislice
