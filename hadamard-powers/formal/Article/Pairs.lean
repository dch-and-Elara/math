import Article.Four

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

namespace Four


def pair (i : Three) := (univ : Finset Ix) \ {none,some i}

@[simp] theorem not_initial (i) : none∉pair i := by simp [pair]
@[simp] theorem in_pair (i j) : some i∈pair j ↔ i≠j := by simp [pair]

theorem pair_size (i) : (pair i).card=2 := by
  rw [pair,card_sdiff_of_subset (subset_univ _),card_univ,num,card_pair (by simp)]

theorem pair_inj : Function.Injective pair := by
  intro i j d
  by_contra m
  have e := (in_pair i j).mpr m
  simp [←d] at e

theorem decomp {S : Finset Ix} (a : S.card=2) (b : none∉S) : ∃ i,S=pair i := by
  have n : (univ \ S).card=2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,num,a]
  have t : none∈univ \ S := mem_sdiff.mpr ⟨mem_univ _,b⟩
  obtain ⟨h,u⟩ := card_eq_one.mp
    (show ((univ \ S).erase none).card=1 by rw [card_erase_of_mem t,n])
  have r := (mem_erase.mp (show h∈(univ \ S).erase none by simp [u])).1
  cases h with
  | none => contradiction
  | some i =>
    refine ⟨i,?_⟩
    have w : univ \ S={none,some i} := by rw [←u,insert_erase t]
    rw [pair,←w];ext;simp

theorem split_sum (p : Perm) {i h : Ix} (b : i≠h) (j : Three) :
    (∑ l∈pair j,quot (signMatrix p i) (signMatrix p h) l)+
      (1 + signMatrix p i (some j)/signMatrix p h (some j))=0 := by
  have k := sum_sdiff (subset_univ {none,some j})
    (f:=quot (signMatrix p i) (signMatrix p h))
  have t := (seed p).exact.2 i h b 1 (by decide) (by decide)
  simp only [sums,pow_one] at t
  rw [t,sum_insert (by simp),sum_singleton] at k
  simpa only [pair,quot,(seed p).torus.col,div_one] using k

theorem balanced {i h : Ix} (p : Perm) (j : Three)
    (d : ∑ l∈pair j,quot (signMatrix p i) (signMatrix p h) l=0) :
    Uniform 2 1 (pair j) (quot (signMatrix p i) (signMatrix p h)) := by
  have k := quot_root ((seed p).powers i) ((seed p).powers h)
  let v := quot (signMatrix p i) (signMatrix p h)
  refine ⟨fun i _ => k i,?_⟩
  intro b e
  have m := uniform_weight (v:=v) (s:=pair j) (by decide : 0<2) (fun i _ => k i)
    (f:=fun _ => 1) (by
      intro l a t;rw [show l=1 by omega];simpa only [Complex.ofReal_one,pow_one,mul_one] using d) e
  simp only [sum_const,nsmul_eq_mul,mul_one,pair_size,Nat.cast_ofNat] at m
  have g : ((pair j |>.filter fun i => v i=b).card:ℝ) = 1 := by linarith
  exact_mod_cast g

theorem all_pairs (p : Perm) (w : Three) :
    Admissible 2 none (signMatrix p) (pair w) (pair (p w)) := by
  refine ⟨⟨pair_size _,pair_size _,not_initial _,not_initial _⟩,?_⟩
  intro i u h t
  apply balanced
  have k := split_sum p (i:=i) (h:=h) (by rintro rfl;contradiction) (p w)
  have a : signMatrix p i (some (p w))= -1 := by
    cases i
    · exact (not_initial _ u).elim
    next i => rw [own,ite_eq_right (p.injective.ne (by simpa using u))]
  have b : signMatrix p h (some (p w))=1 := by
    cases h
    · simp [signMatrix,cell]
    next h =>
      have g : h=w := by simpa using t
      rw [own,g,ite_eq_left rfl]
  simpa [a,b] using k

theorem unique_pair (p : Perm) (w t : Three)
    (a : Admissible 2 none (signMatrix p) (pair w) (pair t)) : t=p w := by
  by_contra m
  let i := p.symm t
  have b : some i∈pair w := (in_pair _ _).mpr (fun e => m (by rw [←e];simp [i]))
  have z := (a.2 _ b none (not_initial _)).vanish (k:=1) (by decide) (by decide)
  simp only [pow_one] at z
  have k := split_sum p (i:=some i) (h:=none) (by simp) t
  rw [z,own,ite_eq_left (p.apply_symm_apply t),(seed p).torus.row] at k
  norm_num at k

end Four
end
end PhasePowers
