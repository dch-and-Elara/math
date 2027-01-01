import Article.Peel

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
variable {I B P G : Type} [Fintype P] [AddCommGroup G]
  {R K L : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
  {x : Word I B} {i j : I}

theorem Exchange.symm (h : Exchange S f i j) : Exchange S f j i := by
  intro y hy
  rw [sw_reverse]
  have e := h y hy
  exact ⟨e.1.symm,e.2⟩

theorem Witness.symm (h : Witness S i j) : Witness S j i := by
  obtain ⟨w,a,b,c⟩ := h
  exact ⟨w,a,b.symm,by rw [sw_reverse];exact c⟩

theorem Block.outside_witness (A : Block R S f K) (hx : x∈S)
    (n : i∉K) (l : j∉K) (w : Witness S i j) : Witness (pin S K x) i j := by
  obtain ⟨u,hu,a,b⟩ := w
  obtain ⟨y,hy,σ,rfl⟩ := A.recover hx u hu
  rw [move_out _ _ n,move_out _ _ l] at a
  rw [Block.outside_swap n l] at b
  have e := (A.permute σ⁻¹ b).1
  rw [←move_mul,mul_inv_cancel,move_one] at e
  exact ⟨y,hy,a,mem_pin.mpr ⟨e,fun k hk => (sw_out y (i:=i) (j:=j) (k:=k) (fun t => n (t ▸ hk))
    (fun t => l (t ▸ hk))).trans ((mem_pin.mp hy).2 _ hk)⟩⟩

theorem Block.lift (A : Block R S f K) (hx : x∈S)
    (B : Block (R \ K) (pin S K x) f L) : Block R S f L := by
  refine ⟨B.inc.trans sdiff_subset,B.ne,?_,?_⟩
  · intro i h
    rw [←A.alphabet hx (mem_sdiff.mp (B.inc h)).2,B.full _ h]
  exact fun i hi j hj ne =>
    A.outside_exchange hx (mem_sdiff.mp (B.inc hi)).2 (mem_sdiff.mp (B.inc hj)).2
      (B.flip i hi j hj ne)

def number (μ : P → ℕ) (n : ℕ) := (univ.filter fun a => μ a=n).card

theorem parts_remove (μ : P → ℕ) (a : P) {n : ℕ} (hn : 0<n) :
    number μ n = (if μ a=n then 1 else 0)+number (remove μ a) n := by
  unfold number
  rw [card_filter,card_filter,←add_sum_erase univ _ (mem_univ a),
    ←add_sum_erase univ (fun i => if remove μ a i=n then 1 else 0) (mem_univ a)]
  rw [show remove μ a a=0 from Function.update_self _ _ _,ite_eq_right hn.ne,zero_add]
  congr 1
  exact sum_congr rfl fun i hi => by simp [remove,(mem_erase.mp hi).1]

/-- An ordered recursive statement of the alternating blocks and the
independent tail. The full support and coefficient rule are recovered
from any chosen orientation by Block.recover and Block.permute. -/
inductive Classified (f : Word I B → G) : Finset I → (P → ℕ) → Finset (Word I B) → Prop
| binary {R : Finset I} {μ : P → ℕ} {S : Finset (Word I B)} (small : ∀ p, μ p ≤ 2) (C : Cube R S f (twos μ)) : Classified f R μ S
| strip {R : Finset I} {μ : P → ℕ} {S : Finset (Word I B)} {K : Finset I} {x : Word I B} (a : P) (tall : Tall μ a) (big : 3 ≤ μ a)
    (A : Block R S f K) (len : K.card = μ a) (hx : x ∈ S)
    (rest : Classified f (R \ K) (remove μ a) (pin S K x)) : Classified f R μ S

structure Family (R : Finset I) (S : Finset (Word I B)) (f : Word I B → G)
    (n : ℕ) (H : Finset (Finset I)) : Prop where
  blocks : ∀ K∈H, Block R S f K ∧ K.card=n
  cover : ∀ i∈R, (letters S i).card=n → ∃ K∈H, i∈K

structure Strong (R : Finset I) (μ : P → ℕ) (S : Finset (Word I B)) (f : Word I B → G) : Prop where
  balance : ∀ i∈R, Balanced S i
  pairs : ∀ i∈R, ∀ j∈R, Witness S i j → Exchange S f i j
  fam : ∀ n, 3≤n → ∃ H, Family R S f n H ∧ H.card = number μ n

theorem Strong.locate (h : Strong R μ S f) (hi : i∈R)
    (a : 3 ≤ (letters S i).card) : ∃ K, Block R S f K ∧ i∈K := by
  obtain ⟨H,v,_⟩ := h.fam _ a
  obtain ⟨K,k,t⟩ := v.cover i hi rfl
  exact ⟨K,(v.blocks K k).1,t⟩

end
end Multislice
