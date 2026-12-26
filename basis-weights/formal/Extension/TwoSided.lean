import Extension.Profile
import Extension.LinearMinor
import Extension.Tame
import Apps.TorsionGap

/-! Simultaneous use of the represented bound on the matroid of choices and its dual. -/
noncomputable section
open Set Journal.Weights
namespace SS3

variable {E G K : Type*} [AddCommGroup G] [Field K]
  {M : Matroid E} {W : E → Set G}

def quotientSpread (M : Matroid E) (W : E → Set G) (L : AddSubgroup G) :=
  spread M (project (QuotientAddGroup.mk' L) W)

def TwoSided (M : Matroid E) (W : E → Set G) : Prop :=
  let H := periods (sums M W)
  Nat.card H * (1 + quotientSpread M W H) ≤ (sums M W).ncard

theorem twoSided_of_projected
    (h : let V := project (periodQuotient (sums M W)) W
         1 + spread M V ≤ (sums M V).ncard) : TwoSided M W := by
  dsimp only at h
  rw [sums_project] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (ncard_eq_card_periods_mul _).symm

variable [Finite E]

theorem upper_of_fine (hv : Valid W) (hf : ∀ e, (W e).Finite) (hb : FineBound M W) :
    1 + upperExcess M W ≤ (sums M W).ncard := by
  have hpos := (Set.ncard_pos (sums_finite_of_lists M W hf)).mpr (sums_nonempty M W hv)
  unfold upperExcess FineBound at *
  omega

private theorem both_of_single (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (h₁ : FineBound (copyMat M W) (fun x => {copyWeight W x}))
    (h₂ : FineBound (copyMat M W)✶ (fun x => {copyWeight W x})) :
    1 + spread M W ≤ (sums M W).ncard := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  obtain ⟨h₁', h₂'⟩ := And.intro
    (upper_of_fine (fun _ => singleton_nonempty _) (fun _ => finite_singleton _) h₁)
    (upper_of_fine (fun _ => singleton_nonempty _) (fun _ => finite_singleton _) h₂)
  rw [sums_singletons, upperExcess_copy M W hv] at h₁'
  rw [sums_singletons, basisSums_dual_card, ← lowerExcess_dual_copies M W hv hf] at h₂'
  rw [sums_eq_basisSums_copyMat M W (fun e _ => hv e), spread]
  omega

theorem copies_aperiodic (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ha : Aperiodic (sums M W)) :
    Aperiodic (sums (copyMat M W) (fun x => {copyWeight W x})) ∧
    Aperiodic (sums (copyMat M W)✶ (fun x => {copyWeight W x})) := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  rw [sums_singletons,sums_singletons]
  rw [sums_eq_basisSums_copyMat M W (fun e _ => hv e)] at ha
  refine ⟨ha,?_⟩
  unfold Aperiodic
  rw [basisSums_dual_periods]
  exact ha

theorem LinearModel.spread_le [CharZero K] (h : LinearModel M K) (hv : Valid W)
    (hf : ∀ e, (W e).Finite) (ha : Aperiodic (sums M W)) :
    1 + spread M W ≤ (sums M W).ncard := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  obtain ⟨h₁,h₂⟩ := copies_aperiodic hv hf ha
  apply both_of_single hv hf
  · exact fine_of_aperiodic_bound h₁ ((h.copies W).bound
      (fun _ => singleton_nonempty _) (fun _ => finite_singleton _))
  · exact fine_of_aperiodic_bound h₂ ((h.copies W).dual.bound
      (fun _ => singleton_nonempty _) (fun _ => finite_singleton _))

theorem LinearModel.twoSided [CharZero K] (h : LinearModel M K)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) : TwoSided M W :=
  twoSided_of_projected (h.spread_le (hv.project _) (fun e => (hf e).image _)
    (projected_aperiodic M W))

omit [AddCommGroup G] [Finite E] in
theorem labelsOn_copies (M : Matroid E) (W : E → Set G) :
    labelsOn (copyMat M W) (fun x => {copyWeight W x}) = labelsOn M W := by
  ext g
  constructor
  · rintro ⟨x,hx,he⟩
    rw [mem_singleton_iff] at he
    exact ⟨copyProj W x,hx,he.symm ▸ x.property⟩
  · rintro ⟨e,he,hg⟩
    exact ⟨⟨(e,g),hg⟩,he,rfl⟩

theorem LinearModel.spread_le_tame {p : ℕ} [CharP K p] (hp : p.Prime)
    (h : LinearModel M K) (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ha : Aperiodic (sums M W)) (ht : NoNTorsion p (differenceGroup (labelsOn M W))) :
    1 + spread M W ≤ (sums M W).ncard := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  obtain ⟨h₁,h₂⟩ := copies_aperiodic hv hf ha
  rw [← labelsOn_copies M W] at ht
  apply both_of_single hv hf
  · exact (h.copies W).fine_tame hp (fun _ => singleton_nonempty _)
      (fun _ => finite_singleton _) h₁ ht
  · exact (h.copies W).dual.fine_tame hp (fun _ => singleton_nonempty _)
      (fun _ => finite_singleton _) h₂ ht

theorem LinearModel.twoSided_tame {p : ℕ} [CharP K p] (hp : p.Prime)
    (h : LinearModel M K) (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : NoNTorsion p (differenceGroup
      (labelsOn M (project (periodQuotient (sums M W)) W)))) : TwoSided M W :=
  twoSided_of_projected (h.spread_le_tame hp (hv.project _) (fun e => (hf e).image _)
    (projected_aperiodic M W) ht)

end SS3
