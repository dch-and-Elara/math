import Article.Single

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {T U : Finset I}

omit [Fintype I] in
theorem Shape.hit (s : Shape q o R S) (a : 0<q) : ∃ i∈R,∃ j,j∈S := by
  obtain ⟨i,m⟩ := card_pos.mp (s.Rsize.symm ▸ a)
  exact ⟨i,m,card_pos.mp (s.Ssize.symm ▸ a)⟩

omit [Fintype I] in
theorem Shape.ext (s : Shape q o R S) (a : 0<q) (t : Shape q o T U)
    (h : ∀ i∈R,∀ j∈S,i∈T ∧ j∈U) : R=T ∧ S=U := by
  obtain ⟨i,m,j,n⟩ := s.hit a
  exact ⟨eq_of_subset_of_card_le (fun u b => (h u b _ n).1) (by rw [s.Rsize,t.Rsize]),
    eq_of_subset_of_card_le (fun v b => (h _ m v b).2) (by rw [s.Ssize,t.Ssize])⟩

omit [Fintype I] in
theorem twist_inj (b : Cells H) (s : Shape q o R S) (a : 0<q) :
    Function.Injective (twist H R S) := by
  intro x y d
  obtain ⟨i,m,j,n⟩ := s.hit a
  have k := congrFun (congrFun d i) j
  simp only [twist,m,n,and_self,↓reduceIte] at k
  exact mul_left_cancel₀ (b i j).nz k

omit [Fintype I] in
theorem twist_distinct (b : Cells H) (s : Shape q o R S) (a : 0<q) (t : Shape q o T U)
    (e : twist H R S z=twist H T U w) (k : z≠1) : R=T ∧ S=U := by
  apply s.ext a t
  intro i m j n
  by_contra l
  have u := congrFun (congrFun e i) j
  rw [twist,ite_eq_left (And.intro m n),twist,ite_eq_right l] at u
  exact k (mul_left_cancel₀ (b i j).nz (u.trans (mul_one _).symm))

omit [Fintype I] in
theorem base_mem (K : Mat I) (R S : Finset I) : K∈Orbit K R S :=
  ⟨1,On.one,twist_one _ _ _⟩

omit [Fintype I] in
theorem Orbit.same (a : H∈Orbit K R S) : Orbit H R S=Orbit K R S := by
  obtain ⟨x,u,rfl⟩ := a
  ext M
  constructor
  · rintro ⟨w,k,rfl⟩
    exact ⟨x*w,u.mul k,(twist_mul _ _ _ _ _).symm⟩
  rintro ⟨w,k,rfl⟩
  exact ⟨w/x,k.div u,by rw [twist_mul,mul_div_cancel₀ _ u.nz]⟩

omit [Fintype I] in
theorem one_common {A B : Mat I} (g : Cells H) (s : Shape q o R S) (a : 0<q)
    (t : Shape q o T U) (d : (R,S)≠(T,U))
    (h : H∈Orbit A R S) (k : H∈Orbit B T U) (m : K∈Orbit A R S) (n : K∈Orbit B T U) : K=H := by
  rw [←Orbit.same h] at m
  rw [←Orbit.same k] at n
  obtain ⟨x,u,rfl⟩ := m
  obtain ⟨w,v,e⟩ := n
  by_cases z : x=1
  · rw [z,twist_one]
  exact (d (Prod.ext (twist_distinct g s a t e.symm z).1 (twist_distinct g s a t e.symm z).2)).elim

theorem Seed.point (h : Seed q 2 o K) (a : 0<q) (n : Fintype.card I=2*q)
    (r : Admissible q o K R S) (u : On z) :
    Seed q 2 o (twist K R S z) ↔ z^q=1 := by
  constructor
  · intro b
    obtain ⟨i,m,j,k⟩ := r.1.hit a
    simpa [twist,m,k,mul_pow,h.powers] using b.powers i j
  intro y
  refine (seed_criterion a n le_rfl).mpr ⟨h.twisted r u,?_⟩
  intro i j;unfold twist;split <;> simp [h.powers,mul_pow,y]

theorem Seed.support (h : Seed q 2 o K) (k : z^q≠1) (i j) :
    twist K R S z i j^q≠1 ↔ i∈R ∧ j∈S := by
  unfold twist;split <;> simp [*,mul_pow,h.powers]

theorem intersect_seed {L : Mat I} (a : 0<q) (n : Fintype.card I=2*q)
    (p : Seed q 2 o K) (r : Admissible q o K R S)
    (u : Seed q 2 o L) (t : Admissible q o L T U)
    (m : H∈Orbit K R S) (l : H∈Orbit L T U) (k : ¬Seed q 2 o H) :
    R=T ∧ S=U := by
  obtain ⟨z,b,rfl⟩ := m
  obtain ⟨w,d,e⟩ := l
  have g := mt (p.point a n r b).mpr k
  have j := mt (u.point a n t d).mpr (show ¬Seed q 2 o (twist L T U w) by rw [e];exact k)
  apply r.1.ext a t.1
  intro i hi x hx
  rw [←u.support j,e,p.support g]
  exact ⟨hi,hx⟩

end
end PhasePowers
