import Article.Bundles

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype E] [Fintype K] {x : E→ℝ} {π : E→K} {T : Family K} {q : T→ℝ}

omit [Fintype E] [Fintype K] in
theorem Compatible.injective {j : Draw T E} (u : Compatible π j) : Function.Injective j.2 :=
  fun i t k => Subtype.ext ((u i).symm.trans ((congrArg _ k).trans (u t)))

omit [Fintype E] [Fintype K] in
theorem Compatible.invert {j : Draw T E} (u : Compatible π j) :
    (output j).image π=j.1.val := by
  ext e
  rw [output,image_image]
  constructor
  · intro a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    simpa only [Function.comp_apply,u i] using i.property
  intro a
  exact mem_image.mpr ⟨⟨e,a⟩,mem_univ _,u _⟩

omit [Fintype E] [Fintype K] in
theorem output_inj {i j : Draw T E} (a : Compatible π i) (b : Compatible π j)
    (m : output i = output j) : i=j := by
  have d : i.1=j.1 := Subtype.ext ((a.invert.symm.trans (congrArg _ m)).trans b.invert)
  obtain ⟨i,f⟩ := i
  obtain ⟨j,g⟩ := j
  change i=j at d
  subst j
  suffices f=g by rw [this]
  ext t
  change univ.image f=univ.image g at m
  have u : f t∈univ.image g := by rw [←m]; exact mem_image_of_mem f (mem_univ _)
  obtain ⟨k,_,e⟩ := mem_image.mp u
  have h : k=t := Subtype.ext ((b k).symm.trans ((congrArg _ e).trans (a t)))
  rw [h] at e;exact e.symm

namespace Projected
variable (d : Projected π x q)
include d

theorem entropy_id :
    entropy (sample π x q) = entropy q + (entropy x - entropy (push x π)) := by
  let g := fun e => score (x e) - score (push x π (π e))
  have b : entropy x - entropy (push x π) = ∑ e,x e*g e := by
    simp only [g,mul_sub,sum_sub_distrib,score_eq]
    rw [push_sum x π (fun i => score (push x π i))]
  have u : entropy q = ∑ j,sample π x q j*score (q j.1) := by
    rw [score_eq,Fintype.sum_sigma]
    simp only [←Finset.sum_mul,d.mass]
  rw [b,←d.expect g,u,score_eq,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : sample π x q j=0
  · simp [a]
  rw [←mul_add]
  congr 1
  have c : q j.1 ≠ 0 := left_ne_zero_of_mul a
  have m : product (assign π x j.1.val) j.2 ≠ 0 := right_ne_zero_of_mul a
  rw [sample,score_mul c m,prod_score m]
  congr 1
  apply sum_congr rfl
  intro i hi
  have t := prod_ne_zero_iff.mp m i hi
  have l := compatible a i
  simp only [assign,conditional,l,↓reduceIte,g] at t ⊢
  exact score_div (fun h => t (by rw [h,zero_div])) (d.base _ c i).ne'

theorem restore {S : Family E}
    (v : ∀ j : Draw T E,Compatible π j → (∀ i,x (j.2 i)≠0) → output j∈S) :
    x∈hull S ∧ entropy q+(entropy x-entropy (push x π)) ≤ H S x := by
  rw [←d.entropy_id]
  apply realize d.law output
  · intro j h
    apply v j (compatible h)
    intro i r
    have m : product (assign π x j.1.val) j.2 ≠ 0 := right_ne_zero_of_mul h
    have b := prod_ne_zero_iff.mp m i (mem_univ _)
    simp [assign,conditional,r] at b
  · exact fun _ _ hi hj => output_inj (compatible hi) (compatible hj)
  intro e
  let g := fun i => if i=e then (1:ℝ) else 0
  have k : ∑ i,x i*g i=x e := by simp [g]
  rw [←k,←d.expect g]
  apply weighted
  intro j h
  rw [←sum_image (compatible h).injective.injOn]
  simp [coord,g,output]
end Projected

end
end MatchingEntropy
