import Article.Necessary

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

structure Upgrade (μ π : P → ℕ) (k : ℕ) : Prop where
  total : size π=size μ
  big : ∀ p, 3≤μ p → π p=μ p
  change : ∀ j, budget π j + (if 1 ≤ j ∧ j≤k then 1 else 0) = budget μ j

def possible (μ : P → ℕ) (k : ℕ) :=
  (1≤twos μ ∧ 1≤ones μ) ∧ ((k=2) ∨ (k=1 ∧ 2≤ones μ))

def fits (μ : P → ℕ) (ν : B → ℕ) (k : ℕ) := possible μ k ∧ ChangeFits μ ν k

variable {k : ℕ} {π : P → ℕ}

theorem upgrade (w : possible μ k) : ∃ π, Upgrade μ π k := by
  obtain ⟨⟨d,e⟩,z⟩ := w
  obtain ⟨p,q,np,hp,hq⟩ : ∃ p q, p≠q ∧ μ p=k ∧ μ q=1 := by
    rcases z with rfl|⟨rfl,l⟩
    · obtain ⟨p,hp⟩ := card_pos.mp d
      obtain ⟨q,hq⟩ := card_pos.mp e
      have a : μ p=2 := (mem_filter.mp hp).2
      have b : μ q=1 := (mem_filter.mp hq).2
      exact ⟨p,q,fun g => by rw [g,b] at a;omega,a,b⟩
    obtain ⟨p,hp,q,hq,n⟩ := one_lt_card.mp l
    exact ⟨p,q,n,(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩
  let t := remove μ q
  let v := Function.update t p (k+1)
  have a : t p=k := by rw [show t p=μ p from Function.update_of_ne np _ _,hp]
  have b : v p=k+1 := Function.update_self _ _ _
  have eq : remove v p=remove t p := by simp [remove,v]
  refine ⟨v,?_,?_,?_⟩
  · have i := remove_sum μ q
    have j := remove_sum t p
    have u := remove_sum v p
    rw [hq] at i
    rw [a] at j
    rw [eq,b] at u
    change size t + 1 = _ at i
    omega
  · intro i g
    have l : i≠p := by rintro rfl;omega
    have n : i≠q := by rintro rfl;omega
    simp [v,t,remove,l,n]
  intro j
  have h := remove_budget μ q j
  have f := remove_budget t p j
  have g := remove_budget v p j
  rw [hq] at h
  change budget t j + _ = _ at h
  rw [a] at f
  rw [eq,b] at g
  split <;> omega

theorem Upgrade.peel (w : Upgrade μ π k) (l : 3≤μ a) :
    Upgrade (remove μ a) (remove π a) k := by
  constructor
  · have h := remove_sum μ a
    have p := remove_sum π a
    rw [w.total,w.big _ l] at p;omega
  · intro u e
    by_cases n : u=a
    · simp [n,remove]
    simpa [remove,n] using w.big u (by simpa [remove,n] using e)
  intro j
  have p := remove_budget π a j
  rw [w.big _ l] at p
  have := remove_budget μ a j
  have := w.change j
  omega

omit [Fintype B] in
theorem Upgrade.fits (w : Upgrade μ π k) (ν : B → ℕ) :
    ChangeFits μ ν k ↔ FitsContent ν π := by
  unfold ChangeFits FitsContent
  apply forall_congr'
  intro T
  rw [← w.change T.card]
  omega

theorem prepare (hn : Fintype.card I=∑ b,ν b) (le : Fintype.card I=size μ)
    (g : fits μ ν k) : ∃ (π : P → ℕ) (x : Word I B) (b : I → P),
      Upgrade μ π k ∧ content univ x = ν ∧ Placement univ x π b := by
  obtain ⟨π,u⟩ := upgrade g.1
  obtain ⟨x,e,h⟩ := (realizable_iff hn).mpr ((u.fits ν).mp g.2)
  obtain ⟨b,w⟩ := global_place h (le.trans u.total.symm)
  exact ⟨π,x,b,u,e,w⟩

omit [Fintype I] [Fintype B] [Fintype P] in
theorem Placement.cut {b : I → P} (p : Placement R x π b) (a : P) :
    Placement (R \ R.filter (fun i => b i=a)) x (remove π a) b := by
  refine ⟨fun u => ?_,fun i hi j hj => p.inj i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1⟩
  by_cases e : u=a
  · subst u
    rw [remove,Function.update_self,card_eq_zero]
    ext i;simp [and_assoc];tauto
  rw [remove,Function.update_of_ne e,←p.slots]
  congr 1
  ext i;simp only [mem_filter,mem_sdiff];grind

end
end Multislice
