import Article.Marginal

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1020000
variable {I B G : Type} [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}

theorem marginal_weight (h : Marginals S f d) (nz : ∀ x∈S, f x≠0) (ne : S.Nonempty) :
    2^d ≤ S.card := by
  induction d generalizing S with
  | zero => rw [pow_zero];exact card_pos.mpr ne
  | succ d ih =>
    obtain ⟨i,g⟩ := nonempty_vary (fun K le => h K (by omega)) nz ne
    have k (b : B) (hb : b∈letters S i) : 2^d ≤ (slice S i b).card :=
      ih (marginal_slice h i b) (fun x hx => nz _ (mem_slice.mp hx).1) (slice_nonempty.mpr hb)
    have e := sum_le_sum k
    rw [weight_eq,sum_const,smul_eq_mul] at e
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ g).trans e

structure Tail (R : Finset I) (S : Finset (Word I B)) (f : Word I B → G) (d : ℕ) : Prop where
  const : frozen R S
  fixed : sameContent R S
  nz : ∀ x∈S, f x≠0
  van : Marginals S f d
  card : S.card = 2^d

namespace Tail
variable (w : Tail R S f d)
include w

theorem ne : S.Nonempty := card_pos.mp (w.card.symm ▸ (by positivity : 0<2^d))

theorem narrow_row (i : I) : (letters S i).card ≤ 2 := by
  cases d with
  | zero =>
    have k : (letters S i).card ≤ S.card := card_image_le
    rw [w.card,pow_zero] at k;omega
  | succ d =>
    have t := sum_le_sum (s:=letters S i) fun b hb =>
      marginal_weight (marginal_slice w.van i b) (fun _ hx => w.nz _ (mem_slice.mp hx).1)
        (slice_nonempty.mpr hb)
    rw [sum_const,smul_eq_mul,weight_eq,w.card,pow_succ'] at t
    exact Nat.le_of_mul_le_mul_right t (by positivity)

theorem observe :
    ∃ (K : Finset I) (x : Word I B), K ⊆ R ∧ K.card = d ∧ x∈S ∧
      ∑ y ∈ pin S K x, f y ≠ 0 := by
  have h : ¬ Marginals S f (d+1) := by
    intro a
    have e := marginal_weight a w.nz w.ne
    rw [w.card] at e
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self d)).not_ge e
  unfold Marginals at h; push Not at h
  obtain ⟨K,l,z,g⟩ := h
  have m : (pin S K z).Nonempty := ne_empty_iff_nonempty.mp fun e => g (by rw [e,sum_empty])
  obtain ⟨x,hx⟩ := m
  obtain ⟨a,k⟩ := mem_pin.mp hx
  have u : pin S (K ∩ R) x = pin S K z := by
    ext y
    rw [mem_pin,mem_pin]
    constructor
    · rintro ⟨s,t⟩
      refine ⟨s,fun i hi => ?_⟩
      by_cases r : i∈R
      · exact (t _ (mem_inter.mpr ⟨hi,r⟩)).trans (k i hi)
      exact (w.const _ s _ a _ r).trans (k i hi)
    exact fun p => ⟨p.1,fun _ e =>
      (p.2 _ (mem_inter.mp e).1).trans (k _ (mem_inter.mp e).1).symm⟩
  rw [←u] at g
  refine ⟨K ∩ R,x,inter_subset_right,?_,a,g⟩
  have v := card_le_card (inter_subset_left (s₁:=K) (s₂:=R))
  exact le_antisymm (by omega) (le_of_not_gt (fun b => g (w.van _ b _)))

theorem third {x y z} (a : x∈S) (b : y∈S) (c : z∈S) (i : I)
    (h : y i ≠ x i) (g : z i ≠ x i) : y i = z i := by
  by_contra n
  have u : ({x i,y i,z i} : Finset B) ⊆ letters S i := by
    simp [insert_subset_iff,mem_letters a i,mem_letters b i,mem_letters c i]
  have e := (card_le_card u).trans (w.narrow_row i)
  simp [Ne.symm h,Ne.symm g,n] at e

end Tail
end
end Multislice
