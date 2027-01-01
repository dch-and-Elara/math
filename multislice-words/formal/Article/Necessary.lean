import Article.Slack

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

theorem threshold_needed (w : Valid R μ S f) (e : S.card=price μ) (hx : x∈S)
    (n : 2 * twos μ < (active R S).card) :
    1 ≤ twos μ ∧ 1 ≤ ones μ ∧ Slack R x μ 1 ∧ (ones μ ≤ 1 → Slack R x μ 2) ∧
    (Rich R S (twos μ) → 2 ≤ twos μ ∧ 2 ≤ ones μ) := by
  induction R using WellFounded.induction (measure (fun A : Finset I => A.card)).wf generalizing μ S with
  | h R ih =>
    by_cases sm : ∀ p, μ p≤2
    · have h : Tail R S f (twos μ) :=
        ⟨w.const,w.fixed,w.nz,tail_marginals w sm,e.trans (two_price sm)⟩
      obtain ⟨C⟩ := h.cube
      have count := (small_counts sm).1
      have k : (active R S).card ≤ R.card := card_filter_le _ _
      have j := w.len
      have d : 1 ≤ twos μ := by
        by_contra! z
        have t := h.card
        rw [show twos μ=0 by omega,pow_zero] at t
        obtain ⟨i,hi⟩ := card_pos.mp (show 0<(active R S).card by omega)
        have b : (letters S i).card≤S.card := card_image_le
        rw [(mem_filter.mp hi).2] at b;omega
      have a := double_slack h hx j sm n
      refine ⟨d,by omega,a.1,a.2,fun r => ?_⟩
      have u := C.pattern.richness.mp r
      have l := C.pattern.many
      refine ⟨?_,by omega⟩
      by_contra! t
      exact (C.pattern.plain.mpr (fun i =>
        (card_le_card (C.pattern.law.sub i)).trans (C.pattern.card.le.trans (by omega)))) r
    obtain ⟨a,_,t,K,A,len⟩ := get_block w e sm
    have step : (R \ K).card < R.card := by
      rw [card_sdiff_of_subset A.inc];have := card_le_card A.inc;omega
    have q := grow_blocks (d:=twos μ) A hx (t.trans len.ge)
    have j := remove_tail t
    have nw := w.peel A hx len
    have sub := ih _ step nw (peel_optimal e A hx len) (mem_pin.mpr ⟨hx,fun _ _ => rfl⟩)
      (by rw [j.1,←q.1];exact n)
    rw [j.1,j.2] at sub
    exact ⟨sub.1,sub.2.1,grow_slack A len hx sub.2.2.1,
      fun p => grow_slack A len hx (sub.2.2.2.1 p),
      fun r => sub.2.2.2.2 (q.2.mp r)⟩

theorem rich_extra (w : Valid R μ S f) (e : S.card=price μ)
    (h : Rich R S (twos μ)) : 2*twos μ < (active R S).card := by
  induction R using WellFounded.induction (measure (fun A : Finset I => A.card)).wf generalizing μ S with
  | h R ih =>
    by_cases sm : ∀ p, μ p≤2
    · have t : Tail R S f (twos μ) :=
        ⟨w.const,w.fixed,w.nz,tail_marginals w sm,e.trans (two_price sm)⟩
      let C := t.cube.some.pattern
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (C.richness.mp h) (by decide : 0<2)) C.many
    obtain ⟨a,_,t,K,A,len⟩ := get_block w e sm
    obtain ⟨x,hx⟩ := w.ne
    have step : (R \ K).card < R.card := by
      rw [card_sdiff_of_subset A.inc];have := card_le_card A.inc;omega
    have q := grow_blocks (d:=twos μ) A hx (t.trans len.ge)
    rw [q.1,←(remove_tail t).1]
    exact ih _ step (w.peel A hx len) (peel_optimal e A hx len)
      (by rw [(remove_tail t).1];exact q.2.mp h)

end
end Multislice
