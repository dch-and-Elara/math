import Extension.TwoSided
import Extension.Trim

/-! No field is assumed in any of the following bounds. -/
noncomputable section
open Set Journal.Weights
namespace SS3
variable {E G : Type*} [Finite E] [AddCommGroup G] {M : Matroid E} {W : E → Set G} {p : ℕ}

theorem spread_le_of_small (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ha : Aperiodic (sums M W)) (hs : min (upperExcess M W) (lowerExcess M W) ≤ 3) :
    1 + spread M W ≤ (sums M W).ncard := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  rw [sums_eq_basisSums_copyMat M W (fun e _ => hv e)] at ha ⊢
  rw [spread,← upperExcess_copy M W hv,lowerExcess_dual_copies M W hv hf]
  rw [← upperExcess_copy M W hv,lowerExcess_dual_copies M W hv hf] at hs
  exact singleton_bound_of_min_excess_le_three _ _ ha hs

theorem twoSided_of_small (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (hs : let V := project (periodQuotient (sums M W)) W
          min (upperExcess M V) (lowerExcess M V) ≤ 3) : TwoSided M W :=
  twoSided_of_projected (spread_le_of_small (hv.project _) (fun e => (hf e).image _)
    (projected_aperiodic M W) hs)

theorem spread_le_of_rank_or_single_corank (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ha : Aperiodic (sums M W))
    (hs : rank M ≤ 3 ∨ (rank M✶ ≤ 3 ∧ ∃ w : E → G, W = fun e => {w e})) :
    1 + spread M W ≤ (sums M W).ncard := by
  apply spread_le_of_small hv hf ha
  rcases hs with h|⟨h,w,rfl⟩
  · exact min_le_of_right_le ((Nat.sub_le _ _).trans h)
  · have hc := singleton_mass_le M w
    have hr := rank_add_dual_rank M
    unfold upperExcess
    omega

theorem aperiodic_upper_gap (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ha : Aperiodic (sums M W)) (ht : NoNTorsion (Nat.factorial (p-1)) G) :
    1 + min (upperExcess M W) (p*(p+1)) ≤ (sums M W).ncard := by
  let q := periodQuotient (sums M W)
  have hi : Function.Injective q := by
    intro x y hxy
    obtain ⟨t,ht',hty⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp hxy
    simpa [ha t ht'] using hty
  have hm : mass M W = effectiveMass M W := by
    apply finsum_eq_of_bijective q ⟨hi,QuotientAddGroup.mk'_surjective _⟩
    intro g
    have he : fibre (project q W) (q g) = fibre W g := by
      ext e
      exact hi.mem_set_image
    rw [he]
  have h := torsion_gap (M := M) hv hf ht
  have hc : effectiveCount M W = (sums M W).ncard := Set.ncard_image_of_injective _ hi
  rw [hc, ← hm] at h
  have hpos := (Set.ncard_pos (sums_finite_of_lists M W hf)).mpr (sums_nonempty M W hv)
  unfold upperExcess
  omega

theorem spread_gap (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ha : Aperiodic (sums M W)) (ht : NoNTorsion (Nat.factorial (p-1)) G) :
    1 + min (spread M W) (p*(p+1)) ≤ (sums M W).ncard := by
  let : Finite (SS3.Copy W) := finite_copy W hf
  have h₁ := aperiodic_upper_gap hv hf ha ht
  have h₂ := aperiodic_upper_gap (fun _ => singleton_nonempty _)
    (fun _ => finite_singleton _) (copies_aperiodic hv hf ha).2 ht
  rw [sums_singletons,basisSums_dual_card,← lowerExcess_dual_copies M W hv hf,
      ← sums_eq_basisSums_copyMat M W (fun e _ => hv e)] at h₂
  unfold spread
  omega

theorem twoSided_gap (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : NoNTorsion (Nat.factorial (p-1)) (G ⧸ periods (sums M W))) :
    let H := periods (sums M W)
    Nat.card H * (1 + min (quotientSpread M W H) (p*(p+1))) ≤ (sums M W).ncard := by
  have h := spread_gap (hv.project _) (fun e => (hf e).image _) (projected_aperiodic M W) ht
  rw [sums_project] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (ncard_eq_card_periods_mul _).symm

theorem twoSided_torsion_free (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : ∀ n : ℕ, 0 < n → NoNTorsion n G) : TwoSided M W := by
  let d := quotientSpread M W (periods (sums M W))
  have h := twoSided_gap (M := M) (p := d) hv hf
    (noTorsion_period_quotient M W hv hf (ht _ (Nat.factorial_pos _)))
  have hd : d ≤ d*(d+1) := by rw [Nat.mul_succ]; omega
  dsimp only at h
  rw [min_eq_left hd] at h
  exact h

end SS3
