import Article.Tests

namespace Multislice.Compress
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1170000

variable {I B G : Type} [AddCommGroup G] {R : Finset I} {d : I → Finset B}
variable {S : Finset (Word I B)} {f : Word I B → G}

def value (t : B → ℕ) (D : Finset (Edge I B)) (n : ℕ) (x : Word I B) (g : G) :=
  ∑ E ∈ D.powerset, test t D E n x g

theorem miss (t : B → ℕ) (n : ℕ) (x : Word I B) (g : G) (h : ¬ good R d x) :
    value t (box R d) n x g = 0 := by
  unfold good at h
  push Not at h
  obtain ⟨i,hi,b⟩ := h
  let p : Edge I B := ⟨i,x i⟩
  let D := box R d
  have a : p ∈ D := mem_sigma.mpr ⟨hi,b⟩
  have e (E : Finset (Edge I B)) : cost t D (insert p E) x = cost t D E x := by
    unfold cost
    apply sum_congr rfl
    intro z _
    by_cases l : z=p
    · subst z;simp [p]
    simp [l]
  change ∑ E ∈ D.powerset, test t D E n x g = 0
  have h' := sum_powerset_insert (notMem_erase p D) (fun E => test t D E n x g)
  rw [insert_erase a,←sum_add_distrib] at h'
  rw [h']
  apply sum_eq_zero
  intro E hE
  have u : p ∉ E := fun m => notMem_erase p D ((mem_powerset.mp hE) m)
  simp only [test,e,card_insert_of_notMem u,pow_succ,mul_neg_one,neg_smul]
  split <;> simp

def best (t : B → ℕ) (D : Finset (Edge I B)) (x : Word I B) :=
  D.filter fun p => t p.2 < t (x p.1)

theorem optimal {t : B → ℕ} (inj : Function.Injective t) {x : Word I B} (gx : good R d x)
    {E : Finset (Edge I B)} (he : E ⊆ box R d)
    (ne : E ≠ best t (box R d) x) :
    cost t (box R d) E x < cost t (box R d) (best t (box R d) x) x := by
  let D := box R d
  let T := best t D x
  have top (p : Edge I B) (a : p ∈ D) :
      (if p ∈ T then t (x p.1) else t p.2) = max (t (x p.1)) (t p.2) := by
    simp only [T,best,mem_filter,a,true_and]
    split <;> omega
  apply sum_lt_sum
  · intro p hp
    rw [top p hp]
    split <;> omega
  have ex : ∃ p ∈ D, ¬(p ∈ E ↔ p ∈ T) := by
    by_contra! h
    apply ne
    ext p
    by_cases l : p ∈ D
    · exact h p l
    exact iff_of_false (mt (fun a => he a) l) (fun a => l (mem_filter.mp a).1)
  obtain ⟨p,hp,m⟩ := ex
  have l : t (x p.1) ≠ t p.2 := fun e =>
    gx _ (mem_sigma.mp hp).1 (by rw [inj e];exact (mem_sigma.mp hp).2)
  refine ⟨p,hp,?_⟩
  simp only [T,best,mem_filter,hp,true_and] at m
  rw [top p hp]
  split
  next e =>
    have u : ¬ t p.2 < t (x p.1) := fun v => m (iff_of_true e v)
    omega
  next e =>
    have u : t p.2 < t (x p.1) := by by_contra hn;exact m (iff_of_false e hn)
    omega

theorem nonzero {t : B → ℕ} (inj : Function.Injective t)
    {x : Word I B} (gx : good R d x) {g : G} (ng : g≠0) :
    ∃ n, value t (box R d) n x g ≠ 0 := by
  let T := best t (box R d) x
  refine ⟨cost t (box R d) T x,?_⟩
  unfold value
  rw [sum_eq_single_of_mem T (mem_powerset.mpr (filter_subset _ _))]
  · simp only [test]
    have a (k : ℕ) : ((-1:ℤ)^k) • g ≠ 0 := by
      induction k with
      | zero => simpa
      | succ k ih => simpa [pow_succ]
    exact a _
  intro E he ne
  exact ite_eq_right (optimal inj gx (mem_powerset.mp he) ne).ne

variable [Fintype B]
def tag (B : Type) [Fintype B] (b : B) := (Fintype.equivFin B b).val
theorem inj_tag (B : Type) [Fintype B] : Function.Injective (tag B) :=
  fun _ _ h => (Fintype.equivFin B).injective (Fin.ext h)

theorem cancel {a : ℕ} (H : Narrow R a S f)
    (hd : ∀ i ∈ R, (d i).card < a) (t : B → ℕ) (n : ℕ) :
    ∑ x ∈ S, value t (box R d) n x (f x) = 0 := by
  unfold value;rw [sum_comm]
  exact sum_eq_zero fun E _ => vanish H t d hd E n

theorem another {a : ℕ} (H : Narrow R a S f)
    (hd : ∀ i ∈ R, (d i).card < a)
    {x : Word I B} (hx : x ∈ S) (nz : f x ≠ 0) (gx : good R d x) :
    ∃ y ∈ S, y≠x ∧ good R d y := by
  obtain ⟨n,hn⟩ := nonzero (inj_tag B) gx nz
  have e := cancel H hd (tag B) n
  by_contra! h
  rw [sum_eq_single_of_mem x hx (fun y hy ne => miss _ _ _ _ (h y hy ne))] at e
  exact hn e

#print axioms another
end
end Multislice.Compress
