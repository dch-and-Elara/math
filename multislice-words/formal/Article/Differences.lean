import Article.TwoOp

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 920000
variable {I B G : Type} [Fintype I] [AddCommGroup G]
    {L : I → Finset I} {M : Finset (Finset I)} {A : Finset I}

def group (L : I → Finset I) (A : Finset I) := univ.filter fun i => L i=A
@[simp] theorem mem_group {i : I} : i∈group L A ↔ L i=A := by simp [group]
def mix (L : I → Finset I) (M : Finset (Finset I)) (x y : Word I B) : Word I B :=
  fun i => if L i∈M then y i else x i

def diff (L : I → Finset I) (M : Finset (Finset I)) (x y : Word I B) (c : G) :=
  ∑ T ∈ M.powerset, ((-1:ℤ)^T.card) • dot (mix L T x y) c

theorem insert_diff (n : A∉M) (x y : Word I B) (c : G) :
    diff L (insert A M) x y c =
      diff L M x y c - diff L M (mix L {A} x y) y c := by
  have e (T) : mix L (insert A T) x y = mix L T (mix L {A} x y) y := by
    ext i
    simp only [mix,mem_insert,mem_singleton];split_ifs <;> tauto
  rw [diff,sum_powerset_insert n,sub_eq_add_neg,diff,diff,←sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have k : A ∉ t := fun m => n ((mem_powerset.mp ht) m)
  rw [e,card_insert_of_notMem k,pow_succ,mul_neg_one,neg_smul]

theorem pair_diff {i j : I} (a : L i∉M) (b : L j∉M) (ne : i≠j)
    (x y : Word I B) (c : G) :
    altOp {i,j} (diff L M x y c) = diff L M x y c - diff L M (sw x i j) y c := by
  unfold diff;rw [map_sum,←sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have n : L i∉t := fun m => a (mem_powerset.mp ht m)
  have l : L j∉t := fun m => b (mem_powerset.mp ht m)
  have h : sw (mix L t x y) i j = mix L t (sw x i j) y := by
    funext p
    by_cases k : p=i
    · rw [k,sw_left];simp [mix,n,l]
    by_cases r : p=j
    · rw [r,sw_right];simp [mix,n,l]
    rw [sw_out _ k r]
    simp [mix,sw_out _ k r]
  rw [map_zsmul,pair_op ne,h,smul_sub]

theorem singleton_content (x y : Word I B) (e : content (group L A) x=content (group L A) y) :
    content univ (mix L {A} x y) = content univ x := by
  funext b
  have split (w : Word I B) : content univ w b = content (univ \ group L A) w b +
      content (group L A) w b := (sum_sdiff (subset_univ _)).symm
  rw [split,split x,e]
  refine congrArg₂ (·+·) (sum_congr rfl (fun i hi => ?_)) (sum_congr rfl (fun i hi => ?_))
  · have k := mt mem_group.mpr (mem_sdiff.mp hi).2
    simp only [mix,mem_singleton,ite_eq_right k]
  simp only [mix,mem_singleton,ite_eq_left (mem_group.mp hi)]

end
end Multislice
