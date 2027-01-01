import Article.Slice

namespace Multislice
open Finset
open scoped Classical
noncomputable section
variable {I B P G : Type} [Fintype P] [AddCommGroup G] {R : Finset I}
  {μ : P → ℕ} {S : Finset (Word I B)} {f : Word I B → G} {a : P}

theorem narrow (w : Valid R μ S f) (ma : Tall μ a) (p : 0<μ a) :
    Narrow R (μ a - 1) S f := by
  intro c k
  apply w.check
  refine ⟨range (μ a - 1),?_⟩
  rw [card_range,filter_true_of_mem (fun i hi => mem_range.mpr (k i hi)),w.len]
  have t := budget_top ma p
  have g := top_pos μ a
  omega

theorem weight_eq (S : Finset (Word I B)) (i : I) :
    ∑ b ∈ letters S i, (slice S i b).card = S.card := by
  have e := sum_fiberwise_of_maps_to (s:=S) (g:=fun x => x i) (t:=letters S i)
    (fun x hx => mem_letters hx i) (fun _ => (1:ℕ))
  simpa [slice] using e

theorem movable [Fintype B] (w : Valid R μ S f) (ma : Tall μ a) (p : 0 < μ a) :
    ∃ i ∈ R, μ a ≤ (letters S i).card := by
  obtain ⟨x,hx⟩ := w.ne
  by_contra! small
  let d := fun i => (letters S i).erase (x i)
  have avoid : Compress.good R d x := fun i _ => notMem_erase _ _
  have k (i) (hi : i∈R) : (d i).card < μ a - 1 := by
    have n := mem_letters hx i
    have := card_pos.mpr (show (letters S i).Nonempty from ⟨_,n⟩)
    rw [show d i = _ from rfl,card_erase_of_mem n]
    have := small i hi
    omega
  obtain ⟨y,hy,ne,g⟩ := Compress.another (narrow w ma p) k hx (w.nz x hx) avoid
  apply ne
  funext j
  by_cases r : j∈R
  · by_contra u
    exact g j r (mem_erase.mpr ⟨u,mem_letters hy _⟩)
  exact w.const _ hy _ hx _ r

variable [Fintype B]

theorem weight (w : Valid R μ S f) : price μ ≤ S.card := by
  induction R using WellFounded.induction (measure (fun U : Finset I => U.card)).wf generalizing μ S with
  | h R ih =>
    by_cases l : size μ=0
    · have g (a : P) : μ a=0 := by
        have h : μ a ≤ size μ := single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) (mem_univ a)
        omega
      simpa [price,g] using card_pos.mpr w.ne
    obtain ⟨a,ma,p⟩ := top_exists (Nat.pos_of_ne_zero l)
    obtain ⟨i,hi,k⟩ := movable w ma p
    have e (b) (hb : b∈letters S i) : price (shorten μ a) ≤ (slice S i b).card :=
      ih (R.erase i) (card_erase_lt_of_mem hi) (w.slice ma p hi hb)
    rw [cost_short p,←weight_eq S i]
    exact (Nat.mul_le_mul_right _ k).trans (by
      simpa only [sum_const,smul_eq_mul] using sum_le_sum e)

theorem alphabet_bound (w : Valid R μ S f) (opt : S.card = price μ)
    (ma : Tall μ a) (p : 0<μ a) {i} (hi : i∈R) : (letters S i).card ≤ μ a := by
  have le := sum_le_sum (s:=letters S i) (fun b hb => weight (w.slice ma p hi hb))
  rw [sum_const,smul_eq_mul,weight_eq,opt,cost_short p] at le
  exact Nat.le_of_mul_le_mul_right le (cost_pos _)

theorem slice_optimal (w : Valid R μ S f) (opt : S.card = price μ)
    (ma : Tall μ a) (p : 0<μ a) {i} (hi : i∈R) (full : (letters S i).card = μ a)
    {b} (hb : b ∈ letters S i) : (slice S i b).card = price (shorten μ a) := by
  have le (c) (hc : c∈letters S i) := weight (w.slice ma p hi hc)
  by_contra ne
  have t := sum_lt_sum le ⟨b,hb,lt_of_le_of_ne (le b hb) (Ne.symm ne)⟩
  rw [sum_const,smul_eq_mul,full,weight_eq,opt,cost_short p] at t
  exact lt_irrefl _ t

theorem H9 (w : Valid R μ S f) (ma : Tall μ a) (p : 0<μ a) :
    (∃ i ∈ R, μ a ≤ (letters S i).card) ∧ price μ ≤ S.card :=
  ⟨movable w ma p,weight w⟩

#print axioms H9
end
end Multislice
