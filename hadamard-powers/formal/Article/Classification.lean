import Article.Recover

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

theorem exact_ready (a : 2≤q) (n : Fintype.card I=2*q) (h : Solution q o H) :
    Ready q 0 0 o H := by
  refine ⟨a,n,le_rfl,by norm_num,le_rfl,by norm_num,h.1,h.approx,h.flip.approx,?_⟩
  intro v k
  have m := k.flat le_rfl zero_le_one
  linarith

omit [Fintype I] in
theorem Snap.zero (a : 0<q) (g : Snap q 0 o H K) : H=K := by
  ext i j : 2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right (g.close i j) (by positivity)))

def Orbit (K : Mat I) (R S : Finset I) : Set (Mat I) :=
  {H | ∃ z,On z ∧ twist K R S z=H}

theorem classification (a : 2≤q) (n : Fintype.card I=2*q) :
    Solution q o H ↔ Seed q 2 o H ∨
      ∃ K R S, Seed q 2 o K ∧ Admissible q o K R S ∧ H∈Orbit K R S := by
  constructor
  · intro h
    have d := exact_ready a n h
    rcases d.dichotomy with ⟨K,g,r⟩ | ⟨i,z,K,_,u,_,k,m,r⟩
    · rw [mul_zero] at r
      rw [r.zero d.pos];exact Or.inl g
    rw [mul_zero] at r
    exact Or.inr ⟨K,_,_,k,m,z,u,by rw [←r.zero d.pos,twist_mul,inv_mul_cancel₀ u.nz,twist_one]⟩
  rintro (h|⟨K,R,S,k,t,z,u,rfl⟩)
  · exact h.exact
  exact k.twisted t u

theorem odd_classification (a : 2≤q) (n : Fintype.card I=2*q) (b : Odd q) :
    Solution q o H ↔ Seed q 2 o H := by
  rw [classification a n]
  exact or_iff_left (by
    rintro ⟨K,R,S,k,t,_⟩
    exact Nat.not_even_iff_odd.mpr b (even_rectangle k a n t))

theorem Classification_gram (a : 2≤q) (n : Fintype.card I=2*q) :
    (Torus o H ∧ Grammian q H) ↔ Seed q 2 o H ∨
      ∃ K R S, Seed q 2 o K ∧ Admissible q o K R S ∧ H∈Orbit K R S :=
  (and_congr_right (fun h : Torus o H => (gram_exact h.on).symm)).trans (classification a n)

theorem seed_criterion (a : 0<q) (n : Fintype.card I=m*q) (b : m≤2) :
    Seed q m o K ↔ Solution q o K ∧ ∀ i j,K i j^q=1 := by
  refine ⟨fun h => ⟨h.exact,h.powers⟩,?_⟩
  rintro ⟨d,r⟩
  refine ⟨d.1,r,fun i h v => ?_⟩
  exact rounded (quot_on (d.1.on _) (d.1.on _)) (d.approx i h v)
    a le_rfl (by norm_num) n b (quot_root (r i) (r h)) (by intro;simp)

theorem Seed.transpose (a : 0<q) (n : Fintype.card I=m*q) (b : m≤2)
    (d : Seed q m o K) : Seed q m o (tr K) :=
  (seed_criterion a n b).mpr ⟨d.exact.flip,fun i j => d.powers j i⟩
#print axioms classification

end
end PhasePowers
