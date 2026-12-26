import Apps.Strict
import Apps.PrimeSize
import Apps.Corank

/-! The strict obstruction grows quadratically with the least prime divisor. -/
open Set Journal.Weights
namespace SS3
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G}

theorem fine_failure_size (hv : Valid W) (ha : Aperiodic (sums M W))
    (hf : ¬ FineBound M W) :
    let p := (Nat.card G).minFac
    1 < Nat.card G ∧ p * (p+1) < (sums M W).ncard := by
  obtain ⟨N,V,t,hv',hs,ha',hr,_,hJ,hsub⟩ := localized_failure hv ha hf
  have hw : TwoCosets (sums N V) := local_coset_witness hv' hs ha' (by omega) hJ
  obtain ⟨X,J,hx,_,hJX,hc⟩ := (hw.shift t hsub).strict_size ha
  have hG := hx.trans_le (Nat.le_of_dvd Nat.card_pos X.card_addSubgroup_dvd_card)
  obtain ⟨h1,h2⟩ := card_gap_minFac hx hJX
  refine ⟨hG,?_⟩
  rw [Nat.mul_succ]
  exact lt_of_le_of_lt (Nat.add_le_add ((Nat.mul_le_mul_left _ h1).trans h2) h1) hc

theorem failure_size_minFac (hv : Valid W) (hf : ¬ Bound M W) :
    let p := (Nat.card (G ⧸ periods (sums M W))).minFac
    p * (p+1) < effectiveCount M W := by
  have hh := (fine_failure_size (hv.project _) (projected_aperiodic M W)
    (fun h => hf (bound_of_projected M W h))).2
  rw [sums_project] at hh
  exact hh

theorem minFac_bound (M : Matroid E) (W : E → Set G) (hv : Valid W) :
    let p := (Nat.card (G ⧸ periods (sums M W))).minFac
    min (p * (p+1) + 1) (1 + effectiveMass M W - rank M) ≤ effectiveCount M W := by
  by_cases h : 1 + effectiveMass M W ≤ effectiveCount M W + rank M
  · exact min_le_of_right_le (Nat.sub_le_iff_le_add.mpr h)
  have hh : ¬ FineBound M (project (periodQuotient (sums M W)) W) := by
    unfold FineBound
    rw [sums_project]
    exact h
  have hc := (fine_failure_size (hv.project _) (projected_aperiodic M W) hh).2
  rw [sums_project] at hc
  exact min_le_of_left_le hc

theorem bound_small_excess_minFac (hv : Valid W)
    (hm : let p := (Nat.card (G ⧸ periods (sums M W))).minFac
          effectiveMass M W ≤ rank M + p * (p+1)) : Bound M W := by
  have hl := minFac_bound M W hv
  apply bound_of_effective
  dsimp only at hm hl
  omega

theorem singleton_bound_corank_minFac (M : Matroid E) (w : E → G)
    (h : let p := (Nat.card (G ⧸ periods (sums M (fun e => {w e})))).minFac
         rank M✶ ≤ p * (p+1)) : Bound M (fun e => {w e}) :=
  bound_small_excess_minFac (fun _ => singleton_nonempty _)
    ((corank_mass_bound M w).trans (Nat.add_le_add_left h _))

end SS3
