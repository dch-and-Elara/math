import Article.Components

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open SimpleGraph

def width (K : Mat I) (D : Component K) (i : I) :=
  (univ.filter fun j => component K i j=D).card

def height (K : Mat I) (D : Component K) (j : I) :=
  (univ.filter fun i => component K i j=D).card

theorem hits (a : Seed q 2 o K) (D : Component K) (i : I) : ∃ j,component K i j=D := by
  induction D using ConnectedComponent.ind with
  | h v =>
    rcases v with ⟨h,j⟩
    by_cases t : i=h
    · subst h;exact ⟨j,rfl⟩
    obtain ⟨l,d,_⟩ := a.neighbor (Ne.symm t) j
    exact ⟨l,ConnectedComponent.sound d.symm.reachable⟩

theorem widths (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q)
    (D : Component K) :
    ∃ w : ℕ,0 < w ∧ (∀ i,width K D i=w) ∧ (∀ j,height K D j=w) := by
  let f := fun d => if d=D then (1:ℝ) else 0
  let Y := values K f
  have g := values_ok K f
  have u := g.level a
  have t := g.flip.level (a.transpose p n le_rfl)
  have k (i) : ∑ j,Y i j=(width K D i:ℝ) := by
    simp only [Y,values,f,←sum_filter,sum_const,nsmul_eq_mul,mul_one,width]
  have l (j) : ∑ i,Y i j=(height K D j:ℝ) := by
    simp only [Y,values,f,←sum_filter,sum_const,nsmul_eq_mul,mul_one,height]
  have z : ∑ i,∑ j,Y i j=Fintype.card I*(width K D o:ℝ) := by
    rw [sum_congr rfl (fun i _ => (u i o).trans (k o)),sum_const,card_univ,nsmul_eq_mul]
  obtain ⟨j,b⟩ := hits a D o
  refine ⟨width K D o,card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩⟩,?_,?_⟩
  · intro i
    exact_mod_cast (k i).symm.trans ((u i o).trans (k o))
  intro j
  rw [sum_comm,sum_congr rfl (fun i _ => (show ∑ x,Y x i=(height K D j:ℝ) from (t i j).trans (l j))),
    sum_const,card_univ,nsmul_eq_mul] at z
  exact_mod_cast mul_left_cancel₀ (by rw [n];positivity : (Fintype.card I:ℝ)≠0) z

end
end PhasePowers
