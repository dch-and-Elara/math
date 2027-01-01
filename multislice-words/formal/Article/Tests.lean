import Article.Checks

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 830000

variable {I B G : Type} [Fintype B] [AddCommGroup G]
variable {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G}

theorem table_sum (R : Finset I) (c : I → ℕ) (x : Word I B) (w : ℕ → B → ℕ) :
    ∑ i ∈ R, w (c i) (x i) = ∑ j ∈ R.image c, ∑ b, table R c x j b * w j b := by
  simp only [table,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [show (∑ j ∈ R.image c, ∑ b : B, ∑ i ∈ R, if c i=j ∧ x i=b then w j b else 0) =
      ∑ i ∈ R, ∑ j ∈ R.image c, ∑ b : B, if c i=j ∧ x i=b then w j b else 0 from by
        simp_rw [sum_comm (s:=univ) (t:=R)]
        rw [sum_comm]]
  refine sum_congr rfl fun i hi => ?_
  simp [ite_and,sum_ite_irrel,mem_image_of_mem c hi]

theorem table_eq_sum {x y : Word I B} {c : I → ℕ} (e : table R c x = table R c y)
    (w : ℕ → B → ℕ) : ∑ i ∈ R, w (c i) (x i) = ∑ i ∈ R, w (c i) (y i) := by
  rw [table_sum R c x w,table_sum R c y w,e]

namespace Compress
abbrev Edge (I B : Type) := (_ : I) × B
def box (R : Finset I) (d : I → Finset B) : Finset (Edge I B) := R.sigma d
def cost (t : B → ℕ) (D E : Finset (Edge I B)) (x : Word I B) :=
  ∑ p ∈ D, if p ∈ E then t (x p.1) else t p.2
def row (d : I → Finset B) (E : Finset (Edge I B)) (i : I) :=
  ((d i).filter (fun b => (⟨i,b⟩:Edge I B) ∈ E)).card
def good (R : Finset I) (d : I → Finset B) (x : Word I B) :=
  ∀ i ∈ R, x i ∉ d i

omit [Fintype B] in
theorem cost_row (R : Finset I) (t : B → ℕ) (d : I → Finset B)
    (E : Finset (Edge I B)) (x : Word I B) :
    cost t (box R d) E x =
      ∑ i ∈ R, (row d E i * t (x i)) +
      ∑ i ∈ R, ∑ b ∈ (d i) with (⟨i,b⟩ : Edge I B) ∉ E, t b := by
  rw [cost,box,sum_sigma,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_ite]
  dsimp only
  rw [sum_const,smul_eq_mul,row]

theorem equal_cost {x y : Word I B} (t : B → ℕ) (d : I → Finset B)
    (E : Finset (Edge I B)) (e : table R (row d E) x = table R (row d E) y) :
    cost t (box R d) E x = cost t (box R d) E y := by
  rw [cost_row,cost_row,table_eq_sum e (fun i b => i*t b)]

def test (t : B → ℕ) (D E : Finset (Edge I B)) (n : ℕ) (x : Word I B) (g : G) : G :=
  if cost t D E x = n then ((-1:ℤ)^E.card) • g else 0

theorem vanish {a : ℕ} (h : Narrow R a S f) (t : B → ℕ) (d : I → Finset B)
    (hd : ∀ i ∈ R, (d i).card < a) (E : Finset (Edge I B)) (n : ℕ) :
    ∑ x ∈ S, test t (box R d) E n x (f x) = 0 := by
  have H := h (row d E) (fun i hi => (card_filter_le _ _).trans_lt (hd _ hi))
  have eq := fiber_sum H (fun x => cost t (box R d) E x = n) (fun x _ y _ e => by
    rw [equal_cost t d E e])
  simp only [test,←sum_filter,←Finset.smul_sum,eq,smul_zero]

end Compress
end
end Multislice
