import Article.Reassemble

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
variable {I B P G : Type} [Fintype I] [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}

theorem necessity (w : Valid R μ S f) (e : S.card=price μ) : Classified f R μ S := by
  induction R using WellFounded.induction (measure (fun V : Finset I => V.card)).wf
    generalizing μ S with
  | h R ih =>
    by_cases small : ∀ a, μ a ≤ 2
    · have tail : Tail R S f (twos μ) :=
        ⟨w.const,w.fixed,w.nz,tail_marginals w small,e.trans (two_price small)⟩
      exact Classified.binary small tail.cube.some
    push Not at small
    obtain ⟨b,hb⟩ := small
    have pos : 0 < size μ := (by omega : 0<μ b).trans_le
      (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) (mem_univ b))
    obtain ⟨a,ma,pa⟩ := top_exists pos
    have g : 3 ≤ μ a := hb.trans_le (ma b)
    have H : Stage R μ S f a :=
      ⟨w,e,ma,g,fun i hi c hc => ih _ (card_erase_lt_of_mem hi.1)
        (w.slice ma pa hi.1 hc) (slice_optimal w e ma pa hi.1 hi.2 hc)⟩
    have ex : ∃ K, Block R S f K ∧ K.card=μ a := by
      rcases Nat.eq_zero_or_pos (number (shorten μ a) (μ a)) with z|n
      · exact ⟨_,(H.single z).reassemble,(H.single z).top_count⟩
      exact H.repeated n
    obtain ⟨K,A,len⟩ := ex
    obtain ⟨x,hx⟩ := w.ne
    have l : (R \ K).card < R.card := by
      rw [card_sdiff_of_subset A.inc]
      have := card_le_card A.inc
      omega
    exact Classified.strip a ma g A len hx (ih _ l (w.peel A hx len) (peel_optimal e A hx len))

theorem H10_forward {ν : B → ℕ} (len : Fintype.card I = size μ)
    (h : f∈CCode I G μ ν) (e : (supp f).card = price μ) :
    Classified f univ μ (supp f) ∧ Strong univ μ (supp f) f := by
  have n : f≠0 := by
    intro z
    have g : supp f=∅ := by simp [z,supp]
    have := cost_pos μ
    rw [g,card_empty] at e
    omega
  have r := necessity (valid_of len h n) e
  exact ⟨r,r.strong⟩

#print axioms necessity
#print axioms H10_forward
end
end Multislice
