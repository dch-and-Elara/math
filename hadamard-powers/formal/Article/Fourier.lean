import Article.Angles

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

def roots (q : ℕ) := Polynomial.nthRootsFinset q (1:ℂ)

@[simp] theorem root_iff (a : 0<q) : z∈roots q ↔ z^q=1 :=
  Polynomial.mem_nthRootsFinset a 1

theorem root_count (a : 0<q) : (roots q).card=q :=
  (Complex.isPrimitiveRoot_exp q a.ne').card_nthRootsFinset

theorem sum_roots {k} (h : 0<k) (b : k<q) : ∑ z∈roots q,z^k=0 := by
  have a := h.trans b
  let p := Complex.exp (2 * Real.pi * Complex.I / q)
  have u : IsPrimitiveRoot p q := Complex.isPrimitiveRoot_exp _ a.ne'
  have hn := (root_unit a On.one u.pow_eq_one).nz
  have e : p^k * ∑ z∈roots q,z^k=∑ z∈roots q,z^k := by
    rw [Finset.mul_sum]
    refine sum_bij (fun z _ => p*z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [root_iff a,mul_pow,u.pow_eq_one,(root_iff a).mp hz,one_mul]
    · exact fun _ _ _ _ => mul_left_cancel₀ hn
    · intro z hz
      refine ⟨z/p,?_,mul_div_cancel₀ _ hn⟩
      rw [root_iff a,div_pow,u.pow_eq_one,(root_iff a).mp hz,div_one]
    · intro z _;rw [mul_pow]
  exact (mul_eq_zero.mp (show (p^k-1)*∑ z∈roots q,z^k=0 from by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left
      (sub_ne_zero.mpr (u.pow_ne_one_of_pos_of_lt h.ne' b))

def Uniform (q m : ℕ) (s : Finset I) (v : I→ℂ) :=
  (∀ i∈s,v i^q=1) ∧ ∀ z : ℂ,z^q=1 → (s.filter fun i => v i=z).card=m

variable {s : Finset I} {v : I→ℂ} {m : ℕ}

theorem counted (a : 0<q) (h : ∀ i∈s,v i^q=1) (d : s.card=m*q)
    (u : ∀ z : ℂ,z^q=1 → (s.filter fun i => v i=z).card ≤ m) : Uniform q m s v := by
  have r : Set.MapsTo v ↑s ↑(roots q) := fun i k => (root_iff a).mpr (h i k)
  refine ⟨h,fun z g => ?_⟩
  have p := sum_eq_sum_iff_of_le (s:=roots q) (g:=fun _ => m)
    (fun z hz => u z ((root_iff a).mp hz))
  exact p.mp (by rw [←card_eq_sum_card_fiberwise r,d,sum_const,root_count a];simp [mul_comm])
    z ((root_iff a).mpr g)

theorem fiber_sum (a : 0<q) (h : ∀ i∈s,v i^q=1) (f : I→ℂ) (k : ℕ) :
    ∑ i∈s,v i^k*f i = ∑ z∈roots q,z^k*∑ i∈s with v i=z,f i := by
  rw [←sum_fiberwise_of_maps_to (f:=fun i => v i^k*f i)
    (t:=roots q) (g:=v) (s:=s) (fun i hi => (root_iff a).mpr (h i hi))]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem Uniform.vanish (d : Uniform q m s v) {k} (h : 0<k) (b : k<q) :
    ∑ i∈s,v i^k=0 := by
  have a := h.trans b
  have e := fiber_sum a d.1 (fun _ => 1) k
  simp only [mul_one,sum_const,nsmul_eq_mul] at e
  rw [e]
  have z := sum_congr (s₁:=roots q) rfl (f:=fun z => z^k*((s.filter fun i => v i=z).card:ℂ))
    (g:=fun z => z^k*(m:ℂ)) (fun z hz => by rw [d.2 z ((root_iff a).mp hz)])
  rw [z,←sum_mul,sum_roots h b,zero_mul]

theorem character (a : 0<q) (h : z^q=1) (k : b^q=1) :
    ∑ j∈range q,(z/b)^j = if z=b then (q:ℂ) else 0 := by
  have u := (root_unit a On.one k).nz
  by_cases c : z=b
  · simp [c,u]
  rw [ite_eq_right c,geom_sum_eq (mt (div_eq_one_iff_eq u).mp c),div_pow,h,k]
  simp

theorem invert (a : 0<q) (h : ∀ i∈s,v i^q=1) (k : b^q=1) (f : I→ℂ) :
    ∑ j∈range q,(∑ i∈s,v i^j*f i)/b^j =
      (q:ℂ)*∑ i∈s with v i=b,f i := by
  simp only [Finset.sum_div]
  rw [sum_comm,Finset.mul_sum,sum_filter]
  apply sum_congr rfl
  intro i hi
  have u : ∑ j∈range q,v i^j*f i/b^j=(∑ j∈range q,(v i/b)^j)*f i := by
    rw [sum_mul];exact sum_congr rfl fun j _ => by rw [div_pow];ring
  rw [u,character a (h i hi) k];split <;> simp

end
end PhasePowers
