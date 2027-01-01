import Article.Lift

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

def Slack (R : Finset I) (x : Word I B) (μ : P → ℕ) (k : ℕ) :=
  ∀ W : Finset B, W.Nonempty → W.card ≤ k → (uses R x W).card < budget μ W.card

def ChangeFits (μ : P → ℕ) (ν : B → ℕ) (k : ℕ) :=
  ∀ W : Finset B, (∑ b∈W, ν b) + (if 1 ≤ W.card ∧ W.card ≤ k then 1 else 0) ≤ budget μ W.card

omit [Fintype B] [Fintype I] in
theorem changeFits (hx : content R x=ν) (h : Fits R x μ) (k : ℕ) :
    ChangeFits μ ν k ↔ Slack R x μ k := by
  subst ν
  constructor
  · intro p W n e
    have t := p W
    rw [←total_uses,ite_eq_left (And.intro (show 1≤W.card from card_pos.mpr n) e)] at t
    exact t
  intro p W
  rw [←total_uses]
  split
  next n => exact p W (card_pos.mp n.1) n.2
  rw [add_zero];exact h _

omit [Fintype B] [Fintype I] in
theorem grow_slack (h : Block R S f K) (n : K.card=μ a) (hx : x∈S)
    {k} (t : Slack (R \ K) x (remove μ a) k) : Slack R x μ k := by
  intro W p l
  have sub : uses K x W ⊆ uses R x W := filter_subset_filter _ h.inc
  have small : (uses K x W).card ≤ min W.card (μ a) := by
    refine le_min (card_le_card_of_injOn x (fun _ m => (mem_filter.mp m).2)
      (fun _ u _ v => h.distinct hx (mem_filter.mp u).1 (mem_filter.mp v).1))
      ((filter_subset _ _ |> card_le_card).trans n.le)
  have u : uses (R \ K) x W = uses R x W \ uses K x W := by
    ext i;simp only [uses,mem_filter,mem_sdiff];tauto
  have b := t W p l
  rw [u,card_sdiff_of_subset sub] at b
  rw [←remove_budget μ a W.card]
  omega

omit [Fintype I] [Fintype B] in
theorem content_frequency {b : B} (h : sameContent R S) (hx : x ∈ S) :
    S.card * content R x b = ∑ i∈R,(slice S i b).card := by
  calc
    _ = ∑ y∈S, content R y b := by
      rw [←smul_eq_mul,←sum_const]
      exact sum_congr rfl fun y hy => congrFun (h _ hx y hy) b
    _ = _ := by
      unfold content
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp [slice]

omit [Fintype I] [Fintype B] in
theorem content_half (h : sameContent R S) (hx : x∈S)
    (v : ∀ i∈R, Balanced S i) (b : B) :
    2 * content R x b + (active R S).card ≤ 2*R.card := by
  have le (i) (m : i∈R) :
      2*(slice S i b).card + (if (letters S i).card=2 then S.card else 0) ≤ 2*S.card := by
    split
    next u =>
      by_cases p : b∈letters S i
      · have t := (v i m).frequency p
        rw [u] at t;omega
      have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt slice_nonempty.mp p))
      omega
    have := card_le_card (slice_sub S i b);omega
  have e := sum_le_sum le
  rw [sum_add_distrib,←mul_sum,←content_frequency h hx,←sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at e
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show S.Nonempty from ⟨x,hx⟩))
  unfold active
  nlinarith

omit [Fintype I] [Fintype B] in
theorem double_slack (h : Tail R S f (twos μ)) (hx : x∈S) (len : R.card=size μ)
    (sm : ∀ a, μ a ≤ 2) (extra : 2*twos μ < (active R S).card) :
    Slack R x μ 1 ∧ (ones μ≤1 → Slack R x μ 2) := by
  obtain ⟨C⟩ := h.cube
  have e := small_counts sm
  have t (b : B) : content R x b < budget μ 1 := by
    have u := content_half h.fixed hx (fun i _ => C.uniform i) b
    omega
  have a : Slack R x μ 1 := by
    intro W m n
    obtain ⟨b,rfl⟩ := card_eq_one.mp (le_antisymm n (card_pos.mpr m))
    rw [total_uses,sum_singleton,card_singleton];exact t b
  refine ⟨a,fun k W m n => ?_⟩
  by_cases q : W.card≤1
  · exact a W m q
  have s := sum_le_sum (s:=W) (f:=content R x) (g:=fun _ => budget μ 1-1)
    (fun b _ => by have := t b;omega)
  have var : 0 < ones μ := by
    have p : (active R S).card ≤ R.card := card_filter_le _ _
    omega
  have l : W.card=2 := by omega
  rw [sum_const,smul_eq_mul,l] at s
  rw [total_uses,l,budget_all _ _ sm]
  omega

end
end Multislice
