import Article.Law

namespace Multislice
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1300000
variable {I B G : Type} [AddCommGroup G]
    {R K A : Finset I} {w : Finset I → Word I B} {L : I → Finset I} {c : G}

def Stable (K : Finset I) (w : Finset I → Word I B) (A : Finset I) :=
  ∀ z ⊆ K, content A (w z)=content A (w ∅)

theorem count_split (x : Word I B) (A : Finset I) (p : I → Prop) [DecidablePred p] (b : B) :
    content (A.filter p) x b + content (A.filter (fun i => ¬p i)) x b = content A x b :=
  sum_filter_add_sum_filter_not A p _

theorem Stable.diff (h : Stable K w A) {J : Finset I} (sub : J⊆A) (k : Stable K w J) :
    Stable K w (A \ J) := by
  intro z hz
  funext b
  have eq (x : Word I B) : content (A \ J) x b + content J x b = content A x b := sum_sdiff sub
  have u := eq (w z)
  rw [h _ hz,k _ hz] at u
  exact Nat.add_right_cancel (u.trans (eq (w ∅)).symm)

namespace Law
variable (H : Law R K w L c)
include H

theorem stable_split (h : Stable K w A) {p} (g : p∈K) :
    Stable K w (A.filter fun i => p∈L i) := by
  let T := A.filter (fun i => p∈L i)
  let D := A.filter (fun i => p∉L i)
  have u : {p}⊆K := singleton_subset_iff.mpr g
  have comp (z) (a : z⊆K) (b) :
      content T (w z) b = content T (w (z ∆ {p})) b := by
    have k : content D (w z) b = content D (w (z ∆ {p})) b := by
      refine sum_congr rfl fun i hi => ?_
      have no := (mem_filter.mp hi).2
      have eq := (H.reads i z a _ (stays_in a u)).mpr (by
        rw [bit_add,show bit (L i) {p}=0 from by simp [bit,no]]
        simp [bit])
      rw [eq]
    have e (y : Word I B) : content T y b + content D y b = content A y b :=
      count_split _ _ (fun i => p ∈ L i) _
    have q := e (w z)
    rw [k,h z a,←h _ (stays_in a u)] at q
    exact Nat.add_right_cancel (q.trans (e (w (z ∆ {p}))).symm)
  intro z a
  funext b
  have t : content T (w z) b + content T (w (z ∆ {p})) b =
      content T (w ∅) b + content T (w (∅ ∆ {p})) b := by
    unfold content
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have y : p ∈ L i := (mem_filter.mp hi).2
    have l : bit (L i) {p}=1 := by simp [bit,y]
    have e0 : bit (L i) ∅=0 := by simp [bit]
    have e1 : bit (L i) (∅ ∆ {p})=1 := by rw [bit_add,e0,l]
    have j : bit (L i) z=0 ∨ bit (L i) z=1 := by unfold bit;omega
    have v := stays_in (empty_subset K) u
    rcases j with eq|eq
    · rw [(H.reads i z a _ (empty_subset _)).mpr (eq.trans e0.symm),
        (H.reads i _ (stays_in a u) _ v).mpr (by rw [bit_add,eq,l,e1])]
    rw [(H.reads i z a _ v).mpr (eq.trans e1.symm),
      (H.reads i _ (stays_in a u) _ (empty_subset _)).mpr (by rw [bit_add,eq,l,e0]),
      add_comm]
  rw [←comp _ a,←comp _ (empty_subset _)] at t
  change content T _ _ = content T _ _
  omega

theorem refine (J : Finset I) (s : J ⊆ K) (U : Finset I) :
    Stable K w (R.filter fun i => ∀ p∈J, (p∈L i ↔ p∈U)) := by
  induction J using Finset.induction_on with
  | empty => simpa [Stable] using H.fixed
  | @insert p J ne ih =>
    obtain ⟨h,k⟩ := insert_subset_iff.mp s
    let T := R.filter fun i => ∀ q∈J, (q∈L i ↔ q∈U)
    have a : Stable K w T := ih k
    have t := H.stable_split a h
    by_cases g : p∈U
    · convert t using 1
      ext i;simp only [T,mem_filter,forall_mem_insert];tauto
    convert a.diff (filter_subset _ _) t using 1
    ext i; simp only [T,mem_filter,mem_sdiff,forall_mem_insert];tauto

theorem groups (U : Finset I) : Stable K w (R.filter fun i => L i=U) := by
  by_cases e : U⊆K
  · have h := H.refine K (by rfl) U
    convert h using 1
    ext i
    rw [mem_filter,mem_filter]
    refine and_congr_right fun _ => ⟨fun t _ _ => by rw [t],fun t => ?_⟩
    ext p
    exact ⟨fun d => (t _ (H.sub i d)).mp d,fun d => (t _ (e d)).mpr d⟩
  have g (i) : L i≠U := fun k => e (k ▸ H.sub i)
  intro z _
  funext b;simp [g,content]

end Law
end
end Multislice
