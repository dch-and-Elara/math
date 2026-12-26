import Apps.PrimeGap
import Apps.TorsionModel
import Apps.TorsionQuotient
import Apps.Assembly

/-! A torsion-sensitive bound, without assuming that the ambient group is finite. -/
open Set Journal.Weights
namespace SS3
variable {G E : Type*} [AddCommGroup G]

private theorem minFac_of_torsion_gap [Finite G] {p : ℕ}
    (ht : NoNTorsion (Nat.factorial (p-1)) G) (hg : 1 < Nat.card G) :
    p ≤ (Nat.card G).minFac := by
  by_contra! h
  have hp := Nat.minFac_prime (ne_of_gt hg)
  have hd : (Nat.card G).minFac ∣ Nat.factorial (p-1) :=
    Nat.dvd_factorial hp.pos (by omega)
  have hn : NoNTorsion (Nat.card G).minFac G := by
    intro x hx
    apply ht
    obtain ⟨k,he⟩ := hd
    rw [he,mul_comm,mul_smul,hx,smul_zero]
  exact prime_not_dvd_card_of_noNTorsion hp hn (Nat.minFac_dvd _)

variable [Finite E] {M : Matroid E} {W : E → Set G} {p : ℕ}

/-- The torsion hypothesis need only hold in the period quotient. -/
theorem torsion_gap_quotient (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : NoNTorsion (Nat.factorial (p-1)) (G ⧸ periods (sums M W))) :
    min (p * (p+1) + 1) (1 + effectiveMass M W - rank M) ≤ effectiveCount M W := by
  let q := periodQuotient (sums M W)
  obtain ⟨B,hB,hfin,V,hv',ha,hc,hm,ht'⟩ := finite_torsion_model M _ (hv.project q)
    (fun e => (hf e).image q) (projected_aperiodic M W) (Nat.factorial_pos _) ht
  rw [sums_project] at hc
  change (sums M V).ncard = effectiveCount M W at hc
  change mass M V = effectiveMass M W at hm
  by_cases h : FineBound M V
  · unfold FineBound at h
    exact min_le_of_right_le (by omega)
  obtain ⟨hg,hs⟩ := fine_failure_size hv' ha h
  have hp := minFac_of_torsion_gap ht' hg
  exact min_le_of_left_le ((Nat.succ_le_of_lt
    ((Nat.mul_le_mul hp (Nat.add_le_add_right hp 1)).trans_lt hs)).trans_eq hc)

theorem torsion_gap (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : NoNTorsion (Nat.factorial (p-1)) G) :
    min (p * (p+1) + 1) (1 + effectiveMass M W - rank M) ≤ effectiveCount M W :=
  torsion_gap_quotient hv hf (noTorsion_period_quotient M W hv hf ht)

theorem bound_of_torsion_excess (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : NoNTorsion (Nat.factorial (p-1)) G)
    (hm : effectiveMass M W ≤ rank M + p * (p+1)) : Bound M W := by
  have := torsion_gap (M := M) hv hf ht
  apply bound_of_effective
  omega

theorem bound_of_torsion_image (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : NoNTorsion (Nat.factorial (p-1)) G)
    (hc : effectiveCount M W ≤ p * (p+1)) : Bound M W := by
  have := torsion_gap (M := M) hv hf ht
  apply bound_of_effective
  omega

/-- No rank restriction for weights in a torsion-free group. -/
theorem bound_torsion_free (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (ht : ∀ n : ℕ, 0 < n → NoNTorsion n G) : Bound M W := by
  apply bound_of_torsion_image (p := effectiveCount M W) hv hf (ht _ (Nat.factorial_pos _))
  rw [Nat.mul_succ]
  omega

theorem seven_value_bound (M : Matroid E) (W : E → Set G)
    (hv : Valid W) (hf : ∀ e, (W e).Finite) :
    min 7 (1 + effectiveMass M W - rank M) ≤ effectiveCount M W :=
  torsion_gap (p := 2) hv hf (noOneTorsion _)

theorem bound_excess_six (hv : Valid W) (hf : ∀ e, (W e).Finite)
    (hm : effectiveMass M W ≤ rank M + 6) : Bound M W :=
  bound_of_torsion_excess (p := 2) hv hf (noOneTorsion _) hm

theorem singleton_bound_torsion_corank (M : Matroid E) (w : E → G)
    (ht : NoNTorsion (Nat.factorial (p-1)) G)
    (hd : rank M✶ ≤ p * (p+1)) : Bound M (fun e => {w e}) :=
  bound_of_torsion_excess (fun _ => singleton_nonempty _) (fun _ => finite_singleton _) ht
    ((corank_mass_bound M w).trans (Nat.add_le_add_left hd _))

theorem singleton_torsion_failure (M : Matroid E) (w : E → G)
    (ht : NoNTorsion (Nat.factorial (p-1)) G) (hf : ¬ Bound M (fun e => {w e})) :
    4 ≤ rank M ∧ p * (p+1) + 1 ≤ rank M✶ ∧ p * (p+1) + 5 ≤ M.E.ncard := by
  have hr := (singleton_failure_size M w hf).1
  have hc : ¬ rank M✶ ≤ p * (p+1) := fun h => hf (singleton_bound_torsion_corank M w ht h)
  have := rank_add_dual_rank M
  omega

theorem singleton_failure_eleven (M : Matroid E) (w : E → G)
    (hf : ¬ Bound M (fun e => {w e})) :
    4 ≤ rank M ∧ 7 ≤ rank M✶ ∧ 11 ≤ M.E.ncard :=
  singleton_torsion_failure (p := 2) M w (noOneTorsion _) hf

theorem singleton_failure_seventeen (M : Matroid E) (w : E → G)
    (ht : NoNTorsion 2 G) (hf : ¬ Bound M (fun e => {w e})) :
    4 ≤ rank M ∧ 13 ≤ rank M✶ ∧ 17 ≤ M.E.ncard :=
  singleton_torsion_failure (p := 3) M w ht hf

theorem singleton_failure_odd_seventeen [Finite G] (M : Matroid E) (w : E → G)
    (ho : Odd (Nat.card G)) (hf : ¬ Bound M (fun e => {w e})) :
    4 ≤ rank M ∧ 13 ≤ rank M✶ ∧ 17 ≤ M.E.ncard := by
  apply singleton_failure_seventeen M w _ hf
  intro x hx
  have h := addOrderOf_dvd_of_nsmul_eq_zero hx
  rcases (Nat.dvd_prime Nat.prime_two).mp h with h|h
  · have hz := addOrderOf_nsmul_eq_zero x
    rwa [h,one_smul] at hz
  · exact False.elim (ho.not_two_dvd_nat (h ▸ addOrderOf_dvd_natCard x))

theorem StableFamily.corank_six (w : E → G) (hd : rank M✶ ≤ 6) :
    StableFamily M (fun e => {w e}) := by
  refine ⟨fun e => singleton_nonempty _,fun e => finite_singleton _,fun K ha => ?_⟩
  apply fine_of_aperiodic_bound ha
  have he : project (QuotientAddGroup.mk' K) (fun e => {w e}) =
      (fun e => {QuotientAddGroup.mk' K (w e)}) := by funext e; exact image_singleton
  rw [he]
  exact singleton_bound_torsion_corank (p := 2) M _ (noOneTorsion _) hd

end SS3
