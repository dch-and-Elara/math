import Article.MoveBlock

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 930000
variable {I B G : Type} [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G}

theorem same_move {x y : Word I B} (h : y∈pin S K x) (σ : Perm K) {i} (hi : i ∈ K) :
    move σ y i = move σ x i := by
  rw [move_in _ _ hi,move_in _ _ hi]
  exact (mem_pin.mp h).2 _ (σ _).property

namespace Block
variable (A : Block R S f K) {x y : Word I B}
include A

theorem factor_sum {M : Type} [AddCommMonoid M] (hx : x∈S) (g : Word I B → M) :
    ∑ y∈S, g y = ∑ σ : Perm K, ∑ z∈pin S K x, g (move σ z) := by
  rw [←Finset.sum_product' univ (pin S K x) (fun σ z => g (move σ z))]
  symm
  refine sum_bij (fun t _ => move t.1 t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact (A.permute u.1 (mem_pin.mp (mem_product.mp hu).2).1).1
  · rintro ⟨σ,y⟩ hy ⟨τ,z⟩ hz e
    have q : σ=τ := A.block_unique hx fun i hi =>
      (same_move (mem_product.mp hy).2 σ hi).symm.trans
        ((congrFun e i).trans (same_move (mem_product.mp hz).2 τ hi))
    subst τ
    have w : y=z := by
      have t := congrArg (move σ⁻¹) e
      simpa only [←move_mul,mul_inv_cancel,move_one] using t
    rw [w]
  intro y hy
  obtain ⟨z,hz,σ,e⟩ := A.recover hx y hy
  exact ⟨(σ,z),mem_product.mpr ⟨mem_univ _,hz⟩,e⟩

theorem count (hx : x∈S) : S.card = K.card.factorial * (pin S K x).card := by
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_perm,Fintype.card_coe]
    using A.factor_sum hx (fun _ => 1 : Word I B → ℕ)

theorem outside_count (hx : x∈S) {i} (n : i∉K) (b : B) :
    (slice S i b).card = K.card.factorial * (slice (pin S K x) i b).card := by
  have e := A.factor_sum hx (fun y => if y i=b then 1 else 0)
  simp_rw [move_out _ _ n] at e
  simpa only [sum_boole,Nat.cast_id,sum_const,smul_eq_mul,card_univ,Fintype.card_perm,
    Fintype.card_coe,slice] using e

theorem outside_balance (hx : x∈S) {i} (n : i∉K) (h : Balanced (pin S K x) i) :
    Balanced S i := by
  unfold Balanced
  rw [←A.alphabet hx n]
  intro b hb c hc
  rw [A.outside_count hx n,A.outside_count hx n,h _ hb _ hc]

omit A in
theorem outside_swap {i j} (n : i∉K) (l : j∉K) (σ : Perm K) (x : Word I B) :
    sw (move σ x) i j = move σ (sw x i j) := by
  funext u
  by_cases e : u=i
  · rw [e,sw_left,move_out _ _ n,sw_left,move_out _ _ l]
  by_cases k : u=j
  · rw [k,sw_right,move_out _ _ l,sw_right,move_out _ _ n]
  rw [sw_out _ e k]
  by_cases h : u∈K
  · have t : (σ ⟨u,h⟩).val ≠ i := fun w => n (w ▸ (σ ⟨u,h⟩).property)
    have r : (σ ⟨u,h⟩).val ≠ j := fun w => l (w ▸ (σ ⟨u,h⟩).property)
    rw [move_in _ _ h,move_in _ _ h,sw_out _ t r]
  rw [move_out _ _ h,move_out _ _ h,sw_out _ e k]

theorem outside_exchange (hx : x∈S) {i j} (n : i∉K) (l : j∉K)
    (h : Exchange (pin S K x) f i j) : Exchange S f i j := by
  intro w hw
  obtain ⟨y,hy,σ,rfl⟩ := A.recover hx w hw
  obtain ⟨d,h,e⟩ := h y hy
  rw [move_out _ _ n,move_out _ _ l,outside_swap n l]
  have k := A.permute σ (mem_pin.mp h).1
  rw [k.2,(A.permute σ (mem_pin.mp hy).1).2,e]
  exact ⟨d,k.1,by simp [twists]⟩

end Block
end
end Multislice
