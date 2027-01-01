import Article.Exponent

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

namespace Four


abbrev Three := Fin 3
abbrev Ix := Option Three
abbrev Perm := Equiv.Perm Three
def cell (i j : Ix) : ℂ := if i=none ∨ j=none ∨ i=j then 1 else -1
def index (p : Perm) : Equiv.Perm Ix := Equiv.optionCongr p
def signMatrix (p : Perm) : Mat Ix := fun i j => cell (index p i) j

@[simp] theorem init (p) : index p none=none := rfl
@[simp] theorem inx (p) (i) : index p (some i)=some (p i) := rfl

theorem own (p) (i j : Three) : signMatrix p (some i) (some j) =
    if p i=j then 1 else -1 := by simp [signMatrix,cell]

theorem num : Fintype.card Ix = 2*2 := by simp [Ix,Three]

theorem row_sum (i h : Ix) (t : i≠h) :
    ∑ j : Ix,cell i j/cell h j=0 := by
  rw [Fintype.sum_option,Fin.sum_univ_three]
  fin_cases i <;> fin_cases h <;> norm_num [cell] at *

theorem seed (p : Perm) : Seed 2 2 none (signMatrix p) := by
  refine (seed_criterion (by decide) num le_rfl).mpr ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro i j;unfold signMatrix cell;split <;> simp [On]
  · intro j;simp [signMatrix,cell]
  · intro i;simp [signMatrix,cell]
  · intro i h d k a b
    have t : k=1 := by omega
    simp only [sums,t,pow_one]
    exact row_sum _ _ (fun e => d ((index p).injective e))
  intro i j;unfold signMatrix cell;split <;> norm_num

theorem perm_inj : Function.Injective signMatrix := by
  intro p r t
  ext i : 1
  have y := congrFun (congrFun t (some i)) (some (r i))
  rw [own,own,ite_eq_left rfl] at y
  split at y
  · assumption
  norm_num at y

variable {K : Mat Ix}

theorem plus (s : Seed 2 2 none K) (i : Three) :
    ∃ j : Three,∀ t : Three,K (some i) (some t) = if j=t then 1 else -1 := by
  let A := univ.filter (fun l : Ix => K (some i) l =1)
  have n : A.card=2 := by
    have b := (s.balanced (some i) none (by simp)).2 1 (by norm_num)
    simpa [quot,s.torus.row] using b
  have a : none∈A := mem_filter.mpr ⟨mem_univ _,s.torus.col _⟩
  obtain ⟨x,y⟩ := card_eq_one.mp (show (A.erase none).card=1 by rw [card_erase_of_mem a,n])
  have j := mem_erase.mp (show x∈A.erase none by rw [y];simp)
  cases x with
  | none => exact (j.1 rfl).elim
  | some l =>
    refine ⟨l,fun t => ?_⟩
    split
    next e => subst t;exact (mem_filter.mp j.2).2
    next e =>
      apply (sq_eq_one_iff.mp (s.powers _ _)).resolve_left
      intro b
      have r : some t∈A.erase none :=
        mem_erase.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,b⟩⟩
      simp [y] at r
      exact e r.symm

theorem exhaust (s : Seed 2 2 none K) : ∃ p,signMatrix p=K := by
  choose f h using plus s
  have u : Function.Injective f := by
    intro i j y
    by_contra b
    have d : K (some i)=K (some j) := by
      ext l;cases l with
      | none => simp [s.torus.col]
      | some t => rw [h,h,y]
    have t := s.exact.2 (some i) (some j) (by simp [b]) 1 (by decide) (by decide)
    norm_num [sums,quot,d,fun l => (s.torus.on (some j) l).nz,num] at t
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨u,rfl⟩)
  refine ⟨p,?_⟩
  ext i j : 2
  cases i with
  | none => simp [s.torus.row,signMatrix,cell]
  | some i =>
    cases j with
    | none => simp [s.torus.col,signMatrix,cell]
    | some j => rw [own];exact (h i j).symm

theorem six : (seeds 2 (none:Ix)).ncard = 6 := by
  have e : seeds 2 (none:Ix) = Set.range signMatrix :=
    Set.ext fun _ => ⟨exhaust,by rintro ⟨p,rfl⟩;exact seed p⟩
  rw [e,Set.ncard_range_of_injective perm_inj,Nat.card_eq_fintype_card,Fintype.card_perm]
  decide

end Four
end
end PhasePowers
