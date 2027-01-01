import Article.Pairs

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

namespace Four


def mark (v : Perm × Three) : Mark Ix := (signMatrix v.1,pair v.2,pair (v.1 v.2))

theorem mark_inj : Function.Injective mark := by
  rintro ⟨p,i⟩ ⟨q,j⟩ k
  exact Prod.ext (perm_inj (congrArg Prod.fst k)) (pair_inj (congrArg (fun a => a.2.1) k))

theorem records : marks 2 (none:Ix)=Set.range mark := by
  ext v
  rcases v with ⟨K,R,S⟩
  constructor
  · rintro ⟨s,a⟩
    change Seed 2 2 none K at s
    obtain ⟨p,rfl⟩ := exhaust s
    obtain ⟨w,rfl⟩ := decomp (S:=R) a.1.Rsize a.1.first
    obtain ⟨t,rfl⟩ := decomp (S:=S) a.1.Ssize a.1.initial
    have m := unique_pair p w t a
    subst t
    exact ⟨(p,w),rfl⟩
  rintro ⟨⟨p,w⟩,h⟩
  rw [←h]
  exact ⟨seed p,all_pairs p w⟩

theorem nine : (circles 2 (none:Ix)).ncard=9 := by
  have b := circle_count (by decide : 0<2) num (none:Ix)
  rw [records,Set.ncard_range_of_injective mark_inj,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_perm] at b
  norm_num [Three,Nat.factorial] at b
  omega

def switch (w : Three) : Perm := Equiv.swap (w+1) (w+2)

theorem switch_cases : ∀ i w : Three,
    (switch w i=i ↔ i=w) ∧ (i≠w → switch w i≠w) := by decide +kernel

theorem switches (x y : Three) : switch x=switch y ↔ x=y := by
  constructor
  · intro e
    exact ((switch_cases _ _).1).mp (by rw [←e];exact (switch_cases x x).1.mpr rfl)
  rintro rfl;rfl

theorem third (i j k : Three) (a : i≠j) (b : i≠k) (c : j≠k) (r : Three)
    (d : r≠i) (e : r≠k) : r=j := by decide +revert +kernel

theorem flip (p : Perm) (w : Three) : twist (signMatrix p) (pair w) (pair (p w)) (-1)=
    signMatrix (p * switch w) := by
  ext i j : 2
  cases i with
  | none => simp [twist,signMatrix,cell]
  | some i =>
    cases j with
    | none => simp [twist,signMatrix,cell]
    | some j =>
      simp only [twist,in_pair,own,Equiv.Perm.mul_apply]
      by_cases a : i=w
      · subst i;simp [(switch_cases w w).1.mpr rfl]
      have k := (switch_cases i w).2 a
      have g := mt (switch_cases i w).1.mp a
      have u := p.injective.ne g
      have b := p.injective.ne k
      have t := p.injective.ne a
      by_cases n : j=p w
      · simp [n,t,b]
      by_cases d : j=p i
      · simp [a,d,t,u]
      have y := third (p i) (p (switch w i)) (p w) u.symm t b j d n
      rw [ite_eq_left ⟨a,n⟩,ite_eq_right (Ne.symm d)]
      norm_num [y]

theorem switch_sign (w : Three) : Equiv.Perm.sign (switch w)= -1 :=
  Equiv.Perm.sign_swap (by fin_cases w <;> decide)

end Four
end
end PhasePowers
