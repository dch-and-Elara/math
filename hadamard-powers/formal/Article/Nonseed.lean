import Article.Isolation

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

def pattern (H : Mat I) (q : ℕ) (R S : Finset I) (z : ℂ) :=
  ∀ i j,H i j^q=if i∈R ∧ j∈S then z else 1

def mask (R S : Finset I) : Vel I := fun i j => if i∈R ∧ j∈S then 1 else 0

omit [Fintype I] in
theorem mask_flat (a : Shape q o R S) : Flat o (mask R S) := by
  simp [Flat,mask,a.first,a.initial]

omit [Fintype I] in
theorem mask_ne (a : Shape q o R S) (p : 0<q) : mask R S ≠ 0 := by
  intro h
  obtain ⟨i,x,j,y⟩ := a.hit p
  have t := congrFun (congrFun h i) j
  simp [mask,x,y] at t

theorem Seed.pattern (a : Seed q 2 o K) (R S : Finset I) (z : ℂ) :
    pattern (twist K R S z) q R S (z^q) := by
  intro i j
  unfold twist;split <;> simp [a.powers,mul_pow]

theorem group_const (p : 0<q) (a : Solution q o H) (d : Null q H X)
    (k : i≠h) (n : S.card=q) (m : z≠w)
    (r : ∀ j∈S,quot (H i) (H h) j^q=z)
    (s : ∀ j,j∉S → quot (H i) (H h) j^q=w)
    {j l} (u : j∈S) (v : l∈S) : X i j-X h j=X i l-X h l := by
  have b := quot_on (a.1.on i) (a.1.on h)
  have t : Vanish q (quot (H i) (H h)) (fun _ => 1) := by
    intro x y g;simpa only [sums,Complex.ofReal_one,mul_one] using a.2 i h k x y g
  have f : Vanish q (quot (H i) (H h)) (fun j => X i j-X h j) := by
    intro x y g;simp only [Complex.ofReal_sub];exact d i h k x y g
  have g := single_weight p b r n
    (fun x y c => by simpa only [Complex.ofReal_one,mul_one] using separate b m r s t y c)
    (fun _ y c => separate b m r s f y c)
  exact mul_left_cancel₀ (by positivity : (q:ℝ)≠0) ((g j u).symm.trans (g l v))

theorem row_pattern (p : 0<q) (n : Fintype.card I=2*q) (a : Solution q o H)
    (t : Tangent q o H X) (m : Shape q o R S) (d : pattern H q R S z) (k : z≠1) :
    (∀ j,j∉S → ∀ i,X i j=0) ∧ (∀ i∈R,∀ j∈S,∀ l∈S,X i j=X i l) := by
  have u (i) (b : i∈R) (h) (c : h∉R) (j) :
      quot (H i) (H h) j ^ q = if j∈S then z else 1 := by
    simp [quot,div_pow,d i j,d h j,b,c]
  have w (i) (b : i∈R) (h) (c : h∉R) (j) (l : j∉S) : X i j=X h j := by
    have s : (univ \ S).card=q := by rw [card_sdiff_of_subset (subset_univ _),card_univ,n,m.Ssize];omega
    have z := group_const p a t.2.1 (i:=i) (h:=h) (by rintro rfl;contradiction)
      s (Ne.symm k) (fun j hj => by rw [u i b h c j,ite_eq_right (mem_sdiff.mp hj).2])
      (fun j hj => by rw [u i b h c j,ite_eq_left (by simpa using hj)])
      (mem_sdiff.mpr ⟨mem_univ _,l⟩) (mem_sdiff.mpr ⟨mem_univ _,m.initial⟩)
    rw [t.1.2,t.1.2,sub_self] at z
    exact sub_eq_zero.mp z
  constructor
  · intro j l h
    by_cases c : h∈R
    · rw [w h c o m.first j l,t.1.1]
    obtain ⟨i,b,_⟩ := m.hit p
    rw [←w i b h c j l,w i b o m.first j l,t.1.1]
  intro i b j v l r
  have h := group_const p a t.2.1 (i:=i) (h:=o) (by rintro rfl;exact m.first b) m.Ssize k
    (fun j hj => by rw [u i b o m.first j,ite_eq_left hj])
    (fun j hj => by rw [u i b o m.first j,ite_eq_right hj]) v r
  simpa only [t.1.1,sub_zero] using h

theorem nonseed (p : 0<q) (n : Fintype.card I=2*q) (a : Solution q o H)
    (t : Tangent q o H X) (m : Shape q o R S) (d : pattern H q R S z) (k : z≠1) :
    ∃ c : ℝ,X=c • mask R S := by
  obtain ⟨b,u⟩ := row_pattern p n a t m d k
  have r : Tangent q o (tr H) (rev X) := ⟨⟨t.1.2,t.1.1⟩,t.2.2,t.2.1⟩
  have f : Shape q o S R := ⟨m.Ssize,m.Rsize,m.initial,m.first⟩
  have h : pattern (tr H) q S R z := by intro i j;simp [tr,d j i,and_comm]
  obtain ⟨y,v⟩ := row_pattern p n a.flip r f h k
  obtain ⟨i,l,j,g⟩ := m.hit p
  refine ⟨X i j,?_⟩
  ext w t
  simp only [Pi.smul_apply,smul_eq_mul,mask]
  by_cases a : w∈R
  · by_cases c : t∈S
    · rw [ite_eq_left (And.intro a c),mul_one,u w a t c j g]
      exact v j g w a i l
    simp [c,b _ c]
  simp [a,show X w t=0 from y w a t]

end
end PhasePowers
