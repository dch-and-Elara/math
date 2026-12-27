import Elongation.Block
import Mathlib.Data.Fintype.Card

open Journal.Blocks
namespace Seven.Elongation

def slot {k : ℕ} (hk : 2 ≤ k) (i : ℕ) : Fin k :=
  ⟨i % k, Nat.mod_lt _ (by omega)⟩

theorem next_ne {k : ℕ} (hk : 2 ≤ k) (i : ℕ) : slot hk i ≠ slot hk (i+1) := by
  intro e
  have p : i % k = (i+1) % k := congrArg Fin.val e
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)] at p
  have h := Nat.mod_lt i (show 0 < k by omega)
  by_cases hl : i % k + 1 < k
  · rw [Nat.mod_eq_of_lt hl] at p
    omega
  · rw [show i % k + 1 = k by omega,Nat.mod_self] at p
    omega

variable {n t a b k : ℕ}

theorem capacity {ι : Type} [Fintype ι] (hk : 2 ≤ k) (c : Fin k) (B : ℕ)
    (active : ι → Prop) [DecidablePred active] (ticket : ι → ℕ)
    (small : ∀ i, active i → ticket i < k * B)
    (inj : ∀ i j, active i → active j → ticket i = ticket j → i = j) :
    (∑ i, if active i then indicator c (slot hk (ticket i)) else 0) ≤ B := by
  classical
  let s := Finset.univ.filter fun i => active i ∧ c = slot hk (ticket i)
  have mem (i : ↥s) : active i.val ∧ c = slot hk (ticket i.val) :=
    (Finset.mem_filter.mp i.property).2
  let f : ↥s → Fin B := fun i =>
    ⟨ticket i.val / k, (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
      (by rw [Nat.mul_comm]; exact small _ (mem i).1)⟩
  have fi : Function.Injective f := by
    intro i j e
    have div : ticket i.val / k = ticket j.val / k := congrArg Fin.val e
    have rem : ticket i.val % k = ticket j.val % k :=
      congrArg Fin.val ((mem i).2.symm.trans (mem j).2)
    apply Subtype.ext
    apply inj _ _ (mem i).1 (mem j).1
    calc
      _ = ticket i.val % k + k * (ticket i.val / k) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [div,rem,Nat.mod_add_div]
  have hc := Fintype.card_le_of_injective f fi
  rw [Fintype.card_coe,Fintype.card_fin] at hc
  refine le_trans (le_of_eq ?_) hc
  unfold s
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : active i <;> simp [indicator,h]

def schedule (hk : 2 ≤ n+1) (t a : ℕ) : BlockColouring (n+1) t :=
  fun i =>
  if i.val < (n+1)*a then
    paint (slot hk i.val) (slot hk i.val)
  else
    let j := 2*(i.val-(n+1)*a)
    paint (slot hk j) (slot hk (j+1))

theorem graph_budget (hk : 2 ≤ n+1) (c : Fin (n+1)) :
    sumFin (fun i => gNullity (colourCounts (schedule hk t a i) c)) ≤ a := by
  rw [sumFin_eq]
  have cap := capacity hk c a (fun i : Fin t => i.val < (n+1)*a) Fin.val
      (fun _ e => e) (fun _ _ _ _ h => Fin.ext h)
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) cap
  intro i _
  unfold schedule
  split
  · exact (typeI _ _).1
  · exact (typeII _ _ _ (next_ne _ _)).1

theorem matching_budget (hk : 2 ≤ n+1)
    (ht : t ≤ (n+1)*a + (n+1)*b/2) (c : Fin (n+1)) :
    sumFin (fun i => hNullity (colourCounts (schedule hk t a i) c)) ≤ b := by
  let active := fun z : Fin t × Fin 2 => ¬z.1.val < (n+1)*a
  let _ : DecidablePred active := fun z => inferInstanceAs (Decidable (¬z.1.val < (n+1)*a))
  let ticket := fun z : Fin t × Fin 2 => 2*(z.1.val-(n+1)*a) + z.2.val
  have small : ∀ z, active z → ticket z < (n+1)*b := by
    rintro ⟨i,j⟩
    simp only [active,ticket]
    omega
  have inj : ∀ z w, active z → active w → ticket z = ticket w → z = w := by
    rintro ⟨i,j⟩ ⟨i',j'⟩
    simp only [active,ticket]
    intro hi hi' h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have cap := capacity hk c b active ticket small inj
  rw [Fintype.sum_prod_type] at cap
  rw [sumFin_eq]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) cap
  intro i _
  rw [Fin.sum_univ_two]
  simp only [active,ticket,Fin.val_zero,Fin.val_one,Nat.add_zero]
  unfold schedule
  by_cases e : i.val < (n+1)*a
  · simpa [e] using (typeI (slot hk i.val) c).2
  · simpa [e] using (typeII _ _ c (next_ne hk (2*(i.val-(n+1)*a)))).2

/-- A common partition into at most k classes, in the two explicit block
nullity functions. Unused colours are allowed. -/
def Feasible (k t a b : ℕ) : Prop :=
  ∃ f : BlockColouring k t,
    (∀ c, sumFin (fun i => gNullity (colourCounts (f i) c)) ≤ a) ∧
    ∀ c, sumFin (fun i => hNullity (colourCounts (f i) c)) ≤ b

theorem threshold (hk : 2 ≤ k) :
    Feasible k t a b ↔ t ≤ k*a + k*b/2 := by
  constructor
  · rintro ⟨f,hg,hh⟩
    exact block_bound hk f hg hh
  · intro ht
    cases k with
    | zero => omega
    | succ n => exact ⟨schedule hk t a, graph_budget hk, matching_budget hk ht⟩

#print axioms threshold
end Seven.Elongation
