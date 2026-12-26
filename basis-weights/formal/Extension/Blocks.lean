import Extension.Unrestricted
import Extension.Exchange

/-! Aperiodic addition with a separate choice of bound in every block. -/
noncomputable section
open Set Journal.Weights
open scoped Pointwise
namespace SS3
variable {G E Q K : Type*} [AddCommGroup G] [AddCommGroup Q]
  {M : Matroid E} {W : E → Set G} {p : ℕ}

/-- A block at an aperiodic projection. -/
def SharpBlock (M : Matroid E) (W : E → Set G) : Prop :=
  Aperiodic (sums M W) → 1 + spread M W ≤ (sums M W).ncard

theorem sharpBlock_connected [Finite E] [Field K] [CharP K p] (hp : p.Prime)
    (h : LinearModel M K) (hc : CircuitConnected M) (w : E → G)
    (ht : NoNTorsion p (differenceGroup (basisSums M w))) :
    SharpBlock M (fun e => {w e}) := by
  have he : labelsOn M (fun e => {w e}) = w '' M.E := by
    ext g
    simp [labelsOn,eq_comm]
  rw [← differenceGroup_image_eq_basisSums M w hc,← he] at ht
  exact fun ha => h.spread_le_tame hp (fun _ => singleton_nonempty _)
    (fun _ => finite_singleton _) ha ht

theorem full_of_all_quotients [Finite G] {S : Set G} (hn : S.Nonempty)
    (h : ∀ H : AddSubgroup G, H ≠ ⊤ → H = periods S →
      Nat.card (G ⧸ H) ≤ (QuotientAddGroup.mk' H '' S).ncard) : S = univ := by
  let H := periods S
  by_cases htop : H = ⊤
  · obtain ⟨s,hs⟩ := hn
    apply Set.eq_univ_of_forall
    intro g
    have hd : g - s ∈ H := by rw [htop]; exact AddSubgroup.mem_top _
    simpa only [add_sub_cancel] using (mem_periods.mp hd s).mpr hs
  · have hsize : Nat.card G ≤ S.ncard := by
      rw [H.card_eq_card_quotient_mul_card_addSubgroup, Nat.mul_comm, ncard_eq_card_periods_mul S]
      exact Nat.mul_le_mul_left _ (h H htop rfl)
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simpa using hsize)

theorem TwoSided.cover [Finite G] [Finite E] (h : TwoSided M W) (hv : Valid W)
    (hK : ∀ L : AddSubgroup G, L ≠ ⊤ → Nat.card (G ⧸ L) ≤ 1 + quotientSpread M W L) :
    sums M W = univ := by
  apply full_of_all_quotients (sums_nonempty M W hv)
  rintro H hH rfl
  apply (hK _ hH).trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := periods (sums M W)))
  exact h.trans_eq (ncard_eq_card_periods_mul _)

variable {ι : Type*} {D : ι → Type*} [∀ i, Finite (D i)]
  {N : (i : ι) → Matroid (D i)} {V : (i : ι) → D i → Set G}

theorem block_lower_bound (s : Finset ι) (B : ι → Set G) (d : ι → ℕ)
    (hf : ∀ i, (B i).Finite) (hn : ∀ i, (B i).Nonempty)
    (ha : Aperiodic (∑ i ∈ s, B i))
    (ht : ∀ i ∈ s, Aperiodic (B i) → 1 + d i ≤ (B i).ncard) :
    1 + ∑ i ∈ s, d i ≤ (∑ i ∈ s, B i).ncard := by
  have hk := kneser_finset s B hf hn ha
  have hb := Finset.sum_le_sum (s := s)
    (fun i hi => ht i hi (aperiodic_of_mem_finset_sum _ B ha hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at hb
  omega

theorem map_block_sum (s : Finset ι) (B : ι → Set G) (q : G →+ Q) :
    q '' (∑ i ∈ s, B i) = ∑ i ∈ s, q '' B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← Set.singleton_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Set.image_add q,ih]

theorem spread_blocks (s : Finset ι) {S : Set G} (he : S = ∑ i ∈ s, sums (N i) (V i))
    (hv : ∀ i, Valid (V i)) (hf : ∀ i e, (V i e).Finite)
    (hb : ∀ i ∈ s, SharpBlock (N i) (project (periodQuotient S) (V i))) :
    1 + ∑ i ∈ s, quotientSpread (N i) (V i) (periods S) ≤ (periodQuotient S '' S).ncard := by
  let q := periodQuotient S
  let B i := sums (N i) (project q (V i))
  have h := congrArg (fun T => q '' T) he
  have hq : q '' S = ∑ i ∈ s, B i := by
    simp only [B,sums_project]
    exact h.trans (map_block_sum _ _ _)
  have ha : Aperiodic (∑ i ∈ s, B i) := hq ▸ aperiodic_image_periodQuotient S
  change _ ≤ (q '' S).ncard
  rw [hq]
  exact block_lower_bound s B _ (fun i => sums_finite_of_lists _ _ (fun e => (hf i e).image q))
    (fun i => sums_nonempty _ _ ((hv i).project q)) ha hb

theorem spread_sigma [Fintype ι] (hv : ∀ i, Valid (V i)) (hf : ∀ i e, (V i e).Finite)
    (hb : ∀ i, SharpBlock (N i) (project
      (periodQuotient (sums (Matroid.sigma N) (sigmaWeights V))) (V i))) :
    let S := sums (Matroid.sigma N) (sigmaWeights V)
    Nat.card (periods S) * (1 + ∑ i, quotientSpread (N i) (V i) (periods S)) ≤ S.ncard := by
  have h := spread_blocks Finset.univ (sums_sigma N V) hv hf (fun i _ => hb i)
  exact (Nat.mul_le_mul_left _ h).trans_eq (ncard_eq_card_periods_mul _).symm

end SS3
