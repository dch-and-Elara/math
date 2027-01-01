import Article.Flip
import Article.Edges

namespace OrthoColor
open Finset
open scoped symmDiff
noncomputable section
set_option maxHeartbeats 1100000
variable {n d : ℕ} {i j k l : Fin n}

def weight (z u v t : Vertex n) :=
  χ t z * (1 - χ t u) * (1 - χ t v)

def mix (F : Vertex n → Op d) (z : Vertex n) := ∑ t, χ t z • F t

theorem differences (F : Vertex n → Op d) (z u v : Vertex n) :
    ∑ t, weight z u v t • F t =
      (mix F z - mix F (z ∆ u)) - (mix F (z ∆ v) - mix F (z ∆ u ∆ v)) := by
  unfold mix
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  simp only [χ_diff,←sub_smul,weight]
  congr 1
  ring

theorem sum_cross (F : Vertex n → Op d) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (_jl : j ≠ l) (kl : k ≠ l) :
    ∑ t ∈ cross i j k l, F t =
      F {i,k} + (F {i,l} + (F {j,k} + F {j,l})) := by
  have f (x y z w : Fin n) (a : x ≠ z) (b : x ≠ w) :
      ({x,y} : Vertex n) ≠ {z,w} :=
    fun h => (show x ∉ ({z,w}:Vertex n) by simp [a,b]) (h ▸ mem_insert_self _ _)
  have g (x y z : Fin n) (a : y ≠ x) (b : y ≠ z) :
      ({x,y} : Vertex n) ≠ {x,z} :=
    fun h => (show y ∉ ({x,z}:Vertex n) by simp [a,b]) (h ▸ (by simp : y ∈ ({x,y}:Vertex n)))
  have h₁ : ({i,k}:Vertex n) ∉ ({{i,l},{j,k},{j,l}} : Finset (Vertex n)) := by
    simp only [mem_insert,mem_singleton]
    exact not_or.mpr ⟨g _ _ _ ik.symm kl,not_or.mpr ⟨f _ _ _ _ ij ik,f _ _ _ _ ij il⟩⟩
  have h₂ : ({i,l}:Vertex n) ∉ ({{j,k},{j,l}} : Finset (Vertex n)) := by
    simp only [mem_insert,mem_singleton]
    exact not_or.mpr ⟨f _ _ _ _ ij ik,f _ _ _ _ ij il⟩
  have h₃ : ({j,k}:Vertex n) ∉ ({{j,l}} : Finset (Vertex n)) :=
    mt mem_singleton.mp (g _ _ _ jk.symm kl)
  rw [cross,sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_singleton]

/-- Swapping two disjoint mixed-sign pairs retains exactly the four
cross terms. This applies to every Fourier coefficient of the edge equation. -/
theorem rectangle (hn : 8 ≤ n) (F : Vertex n → Op d)
    (hF : ∀ t, t ≠ ∅ → t.card ≠ 2 → F t = 0)
    (hz : ∀ z ∈ bal n, mix F z = 0)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    F {i,k} + F {j,l} = F {i,l} + F {j,k} := by
  obtain ⟨z,h,hi,hj,hk,hl⟩ := pattern hn ij ik il jk jl kl
  let u : Vertex n := {i,j}
  let v : Vertex n := {k,l}
  have a : z ∆ u ∈ bal n := flip_bal h hi hj
  have b : z ∆ v ∈ bal n := flip_bal h hk hl
  have ka : k ∈ z ∆ u := by simp [mem_symmDiff,u,hk,ik.symm,jk.symm]
  have la : l ∉ z ∆ u := by simp [mem_symmDiff,u,hl,il.symm,jl.symm]
  have c : z ∆ u ∆ v ∈ bal n := flip_bal a ka la
  have zero := differences F z u v
  rw [hz _ h,hz _ a,hz _ b,hz _ c,sub_zero,sub_zero] at zero
  have e : ∑ t ∈ cross i j k l, weight z u v t • F t = 0 := by
    refine (sum_subset (subset_univ _) ?_).trans zero
    intro t _ ht
    by_cases he : t = ∅
    · subst t;simp [weight]
    by_cases ht2 : t.card = 2
    · by_cases t1 : χ t u = 1
      · simp [weight,t1]
      by_cases t2 : χ t v = 1
      · simp [weight,t2]
      exact (ht (cross_mem ij ik il jk jl kl ht2 t1 t2)).elim
    rw [hF t he ht2,smul_zero]
  have w1 : weight z u v {i,k} = 4 := by
    simp [weight,χ,u,v,coord,hi,hk,ik,ij,il,jk.symm,ik.symm];norm_num
  have w2 : weight z u v {i,l} = -4 := by
    simp [weight,χ,u,v,coord,hi,hl,il,ik,jl.symm,il.symm];norm_num
  have w3 : weight z u v {j,k} = -4 := by
    simp [weight,χ,u,v,coord,hj,hk,jk,jl,ik.symm,jk.symm];norm_num
  have w4 : weight z u v {j,l} = 4 := by
    simp [weight,χ,u,v,coord,hj,hl,jl,jk,il.symm,jl.symm];norm_num
  rw [sum_cross _ ij ik il jk jl kl,w1,w2,w3,w4] at e
  have e' := congrArg (fun x : Op d => (1/4:ℝ) • x) e
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (e'.trans (smul_zero _))
  module

end
end OrthoColor
