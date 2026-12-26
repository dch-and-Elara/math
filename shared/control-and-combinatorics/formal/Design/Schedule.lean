import Design.Counts

namespace Journal.Forests
open scoped Classical
open Finset

abbrev Slots (k : ℕ) (b : Fin t) := {c : Fin t // c ≠ b} × Fin 3 × Fin (2*k)
abbrev Rounds (k t : ℕ) := Fin t × Fin 3 × Fin (2*k)

theorem slots_card (k : ℕ) (b : Fin t) :
    Fintype.card (Slots k b) = (t-1) * (3*(2*k)) := by
  have he : Fintype.card {c : Fin t // c = b} = 1 := by simp
  have hn : Fintype.card {c : Fin t // c ≠ b} = t-1 := by
    simpa only [Fintype.card_fin, he] using Fintype.card_subtype_compl (fun c => c = b)
  simp only [Slots, Fintype.card_prod, Fintype.card_fin, hn]

def schedule (f : ∀ b : Fin t, Slots k b → BlockLabel k → Prop) (x : Rounds k t)
    (e : SplitLabel k t) : Prop :=
  if h : x.1 = e.1 then special x.2.1 e.2 else f e.1 (⟨x.1,h⟩,x.2) e.2

theorem schedule_total (hk : 2 ≤ k) (ht : 3*k*(k-1)/2 < t)
    (f : ∀ b : Fin t, Slots k b → BlockLabel k → Prop)
    (hf : ∀ b i j, ∑ x, (if f b x (i,j) then 1 else 0 : ℕ) = demand t i j)
    (e : SplitLabel k t) :
    ∑ x, (if schedule f x e then 1 else 0 : ℕ) = 2 * (3*t+k-1) := by
  obtain ⟨b,i,j⟩ := e
  rw [Fintype.sum_prod_type, ← Fintype.sum_subtype_add_sum_subtype (fun c => c = b)]
  rw [show @univ {x : Fin t // x = b} (Subtype.fintype (fun c => c = b)) =
        @univ {x : Fin t // x = b} (Fintype.subtypeEq b) from
        congrArg (@Finset.univ _) (Subsingleton.elim _ _)]
  have hspecial :
      (∑ c : {c // c = b}, ∑ y : Fin 3 × Fin (2*k),
        (if schedule f (c.val,y) (b,i,j) then 1 else 0 : ℕ)) = 2*k * hits i j := by
    have hc : Fintype.card {c : Fin t // c = b} = 1 := by simp
    have hy (c : {c // c = b}) (y : Fin 3 × Fin (2*k)) :
        schedule f (c.val,y) (b,i,j) ↔ special y.1 (i,j) := by simp [schedule,c.property]
    simp_rw [hy]
    rw [sum_const,card_univ,hc,one_smul,Fintype.sum_prod_type]
    unfold hits
    rw [mul_sum]
    exact sum_congr rfl (fun a _ => by by_cases h : special a (i,j) <;> simp [h])
  rw [add_comm]
  refine Eq.trans (congrArg₂ Nat.add ?_ hspecial) (demand_eq hk ht i j)
  rw [← hf b i j, Fintype.sum_prod_type (fun x : Slots k b => (if f b x (i,j) then 1 else 0 : ℕ))]
  refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
  simp only [schedule, dite_eq_right c.property]

end Journal.Forests

