import Article.DiffSpan

namespace Multislice
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1000000
variable {α M : Type} [AddCommGroup M]

def mob (g : Finset α → M) (S : Finset α) :=
  ∑ t∈S.powerset, ((-1:ℤ)^t.card) • g t

theorem mob_add (f g : Finset α → M) (S : Finset α) :
    mob (fun t => f t+g t) S = mob f S + mob g S := by simp [mob,smul_add,sum_add_distrib]

theorem mob_insert (f : Finset α → M) {S : Finset α} {a} (n : a∉S) :
    mob f (insert a S) = mob f S - mob (fun t => f (insert a t)) S := by
  unfold mob
  rw [sum_powerset_insert n,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun t h => by
    rw [card_insert_of_notMem (fun e => n (mem_powerset.mp h e)),pow_succ,mul_neg_one,neg_smul]

theorem inversion (f : Finset α → M) (S : Finset α) : mob (mob f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [mob]
  | @insert a S n ih =>
    rw [mob_insert _ n]
    have g : mob (fun t => mob f (insert a t)) S =
        mob (mob f) S - mob (mob (fun u => f (insert a u))) S := by
      unfold mob at *
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro t h
      rw [←smul_sub]
      exact congrArg _ (mob_insert f (fun e => n (mem_powerset.mp h e)))
    rw [g,sub_sub_cancel,ih]

variable {I : Type}

def hit (z A : Finset I) := bit A z=1

theorem van_small {K : Finset I} {J : Finset (Finset I)}
    (v : Finset I) (sub : v ⊆ K) (ne : v≠∅) (even : ∀ A∈J, bit A v = 0)
    (c : M) (tw : v.card%2=1 ∨ c+c=0) :
    ∑ z∈K.powerset with (∀ A∈J, hit z A), ((-1:ℤ)^z.card) • c = 0 := by
  apply sum_involution (fun z _ => z ∆ v)
  · intro z hz
    rcases tw with odd|t
    · have e : (-1:ℤ)^(z ∆ v).card = -(-1:ℤ)^z.card := by
        have a : ((z ∆ v).card % 2) = (z.card%2+v.card%2)%2 := by
          simpa [bit,inter_eq_right.mpr (stays_in (mem_powerset.mp (mem_filter.mp hz).1) sub),
            inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp hz).1),inter_eq_right.mpr sub] using
            bit_add K z v
        have h (n : ℕ) : (-1:ℤ)^n = (-1:ℤ)^(n%2) := by
          conv_lhs => rw [←Nat.mod_add_div n 2,pow_add,pow_mul]
          simp
        rw [h (z ∆ v).card,h z.card,a,odd]
        have r : z.card%2=0 ∨ z.card%2=1 := by omega
        rcases r with r|r <;> rw [r] <;> decide
      rw [e,neg_smul,add_neg_cancel]
    have same (k : ℕ) : ((-1:ℤ)^k) • c = c := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,mul_neg_one,neg_smul,ih,neg_eq_of_add_eq_zero_left t]
    rw [same,same,t]
  · intro z _ _ h
    exact ne (by
      have e := congrArg (fun u => z ∆ u) h
      simpa [symmDiff_symmDiff_cancel_left] using e)
  · intro z h
    obtain ⟨n,k⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_powerset.mpr (stays_in (mem_powerset.mp n) sub),fun A u => ?_⟩
    rw [hit,bit_add,even _ u,k _ u]
  intro z _
  exact symmDiff_symmDiff_cancel_right _ _

end
end Multislice
