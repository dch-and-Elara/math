import Article.Grow

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

def choices (L : I → Finset I) (x y : Word I B) (z : Finset I) : Word I B :=
  fun i => if bit (L i) z=0 then x i else y i

structure Design (R K : Finset I) (L : I → Finset I) (x y : Word I B) (c : G) : Prop where
  sub : ∀ i, L i ⊆ K
  localize : ∀ i, L i≠∅ → i∈R
  change : ∀ i, L i≠∅ → x i≠y i
  count : ∀ A : Finset I, A≠∅ → content (group L A) x=content (group L A) y
  single : c+c≠0 → ∀ i, (L i).card ≤ 1
  basis : ∀ p∈K, ∃ i∈R,L i={p}

structure Built (R : Finset I) (μ : P → ℕ) (x : Word I B) (c : G) (f : Word I B → G) : Prop where
  member : f ∈ localCode R G μ (content univ x)
  anchor : f x=c
  fixed : ∀ y∈supp f, ∀ i, i∉R → y i=x i
  card : (supp f).card = price μ

variable {J : I → Finset I} {c : G}

theorem mix_content (M : Finset (Finset I)) (h : ∀ A∈M, content (group J A) x=content (group J A) y) :
    content univ (mix J M x y) = content univ x := by
  induction M using Finset.induction_on with
  | empty => simp [show mix J ∅ x y=x by ext;simp [mix]]
  | @insert A M n ih =>
    have e : mix J (insert A M) x y = mix J {A} (mix J M x y) y := by
      ext i;simp only [mix,mem_insert,mem_singleton];split_ifs <;> tauto
    have k : content (group J A) (mix J M x y) = content (group J A) y := by
      rw [←h A (mem_insert_self _ _)]
      funext b
      exact sum_congr rfl fun i hi => by simp [mix,mem_group.mp hi,n]
    rw [e,singleton_content _ _ k,ih (fun T hT => h _ (mem_insert_of_mem hT))]

namespace Design
variable (D : Design R K J x y c)

include D in
theorem law : Law R K (choices J x y) J c := by
  refine ⟨D.sub,fun i h => not_ne_iff.mp (mt (D.localize i) h),?_,D.single,?_⟩
  · intro i z _ u _
    by_cases n : J i=∅
    · simp [choices,bit,n]
    have a : bit (J i) z=0 ∨ bit (J i) z=1 := by unfold bit;omega
    have b : bit (J i) u=0 ∨ bit (J i) u=1 := by unfold bit;omega
    rcases a with a|a <;> rcases b with b|b <;> simp [choices,a,b,D.change i n,(D.change i n).symm]
  intro z _
  let M := (univ.image J).filter (hit z)
  have t : choices J x y z = mix J M x y := by
    funext i
    have h := mem_image_of_mem J (mem_univ i)
    have a : bit (J i) z=0 ∨ bit (J i) z=1 := by unfold bit;omega
    rcases a with a|a <;> simp [choices,mix,M,hit,h,a]
  have u := mix_content (J:=J) (x:=x) (y:=y) M (fun A h =>
    D.count _ (by intro e;have g := (mem_filter.mp h).2;simp [e,hit,bit] at g))
  have o (w : Word I B) : content univ w = fun b =>
      content (univ \ R) w b + content R w b := funext fun _ => (sum_sdiff (subset_univ _)).symm
  rw [←t,o,o x] at u
  have base : choices J x y ∅=x := by ext;simp [choices,bit]
  rw [base]
  funext b
  have same : content (univ \ R) (choices J x y z) b = content (univ \ R) x b := by
    apply sum_congr rfl
    intro i hi
    have ne := not_ne_iff.mp (mt (D.localize i) (mem_sdiff.mp hi).2)
    simp [choices,ne,bit]
  have v := congrFun u b
  rw [same] at v
  exact Nat.add_left_cancel v
end Design

theorem Built.grow {g : Word I B → G} (h : Built (R \ K) (remove μ a) x c g)
    (nc : c≠0) (inc : K⊆R) (len : K.card=μ a) (inj : Set.InjOn x K) :
    Built R μ x c (altOp K g) ∧ supp (altOp K g) = Multislice.grow K (supp g) := by
  have fix : FixedOn (supp g) K x := fun y hy i hi => h.fixed y hy i fun t => (mem_sdiff.mp t).2 hi
  have e := grow_support fix inj
  have hx : x∈supp g := mem_supp.mpr (h.anchor.trans_ne nc)
  refine ⟨⟨add_block inc len h.member,?_,?_,?_⟩,e⟩
  · simpa [twists,h.anchor] using grow_eval fix inj 1 hx
  · intro y hy j n
    rw [e,grow_mem] at hy
    obtain ⟨σ,z,m,rfl⟩ := hy
    rw [move_out _ _ (fun t => n (inc t))]
    exact h.fixed _ m _ fun t => n (mem_sdiff.mp t).1
  rw [e,grow_card fix inj,h.card,len,remove_cost]

end
end Multislice
