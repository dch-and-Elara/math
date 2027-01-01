import Article.Gauge

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

open SimpleGraph
def graph (K : Mat I) : SimpleGraph (I×I) where
  Adj v w := v.1≠w.1 ∧ v.2≠w.2 ∧ K v.1 v.2 * K w.1 w.2 = K v.1 w.2 * K w.1 v.2
  symm := by
    constructor
    rintro v w ⟨m,k,y⟩
    exact ⟨m.symm,k.symm,by rw [mul_comm _ (K v.1 v.2),y,mul_comm]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Component (K : Mat I) := (graph K).ConnectedComponent
def component (K : Mat I) (i j : I) : Component K := (graph K).connectedComponentMk (i,j)
def count (K : Mat I) := Nat.card (Component K)

variable {j l : I}

omit [Fintype I] in
theorem corner (u : Cells K) (d : i≠h) (a : j≠l) :
    (graph K).Adj (i,j) (h,l) ↔ quot (K i) (K h) j=quot (K i) (K h) l := by
  change (i≠h ∧ j≠l ∧ K i j * K h l=K i l * K h j) ↔ _
  rw [and_iff_right d,and_iff_right a,quot,quot]
  rw [div_eq_div_iff (u h j).nz (u h l).nz]

omit [Fintype I] in
theorem opposite (e : (graph K).Adj (i,j) (h,l)) : (graph K).Adj (i,l) (h,j) :=
  ⟨e.1,e.2.1.symm,e.2.2.symm⟩

omit [Fintype I] in
theorem cross_tr (e : (graph K).Adj (i,j) (h,l)) : (graph (tr K)).Adj (j,i) (l,h) :=
  ⟨e.2.1,e.1,e.2.2.trans (mul_comm _ _)⟩

theorem Seed.neighbor (u : Seed q 2 o K) (d : i≠h) (j : I) :
    ∃! l,(graph K).Adj (i,j) (h,l) := by
  let v := quot (K i) (K h)
  let s := univ.filter fun t => v t=v j
  have z : j∈s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have a : s.card=2 := (u.balanced _ _ d).2 _ ((u.balanced _ _ d).1 j (mem_univ _))
  obtain ⟨l,b⟩ := card_eq_one.mp (show (s.erase j).card=1 by rw [card_erase_of_mem z,a])
  have t (k) : (graph K).Adj (i,j) (h,k) ↔ k=l := by
    rw [←mem_singleton,←b,mem_erase]
    have i' : k∈s ↔ v j=v k := by simp [s,eq_comm]
    rw [i']
    constructor
    · intro y
      exact ⟨y.2.1.symm,(corner u.torus.on d y.2.1).mp y⟩
    exact fun y => (corner u.torus.on d y.1.symm).mpr y.2
  exact ⟨l,(t l).mpr rfl,fun k h => (t k).mp h⟩

theorem Seed.block (u : Seed q 2 o K) (r : (graph K).Adj (i,j) (h,l)) :
    (univ.filter fun b => quot (K i) (K h) b=quot (K i) (K h) j)={j,l} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,
      ((corner u.torus.on r.1 r.2.1).mp r).symm⟩))) ?_
  rw [(u.balanced i h r.1).2 _ ((u.balanced i h r.1).1 j (mem_univ _)),card_pair r.2.1]

theorem Seed.partners (u : Seed q 2 o K) (d : i≠h) :
    ∃ f : I≃I,∀ j,(graph K).Adj (i,j) (h,f j) := by
  choose f a k using u.neighbor d
  have m : Function.Involutive f := fun j => (k _ _ (opposite (a j))).symm
  exact ⟨m.toPerm,a⟩

theorem Seed.degree (u : Seed q 2 o K) (i j) :
    (graph K).degree (i,j)=Fintype.card I-1 := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree,←card_univ,←card_erase_of_mem (mem_univ i)]
  refine card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro p hp
    exact mem_erase.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _ |>.mp hp).1.symm,mem_univ _⟩
  · rintro ⟨h,l⟩ a ⟨h',l'⟩ b e
    change h=h' at e
    subst h'
    rw [SimpleGraph.mem_neighborFinset] at a b
    exact Prod.ext rfl ((u.neighbor a.1 j).unique a b)
  intro h m
  obtain ⟨l,k,_⟩ := u.neighbor (mem_erase.mp m).1.symm j
  exact ⟨(h,l),by rw [SimpleGraph.mem_neighborFinset];exact k,rfl⟩

end
end PhasePowers
