import Apps.Dual
import SS3.Theorem

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E]

theorem rank_add_dual_rank (M : Matroid E) : rank M + rank M✶ = M.E.ncard := by
  have hM : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
  have hD : M✶.eRank ≠ ⊤ := (M✶.eRank_ne_top_iff).mpr inferInstance
  simpa only [rank, ENat.toNat_add hM hD, ← Set.ncard_def] using
    congrArg ENat.toNat M.eRank_add_eRank_dual

variable [AddCommGroup G]

/-- Projecting a single label through the sumset's period quotient still gives
one label per element, so the total fibre rank is at most the ground size. -/
theorem corank_mass_bound (M : Matroid E) (w : E → G) :
    mass M (project (periodQuotient (sums M (fun e => {w e}))) (fun e => {w e})) ≤
      rank M + rank M✶ := by
  let q := periodQuotient (sums M (fun e => {w e}))
  have hp : project q (fun e => {w e}) = fun e => {q (w e)} := by
    funext e
    simp [project]
  change mass M (project q (fun e => {w e})) ≤ rank M + rank M✶
  rw [hp, rank_add_dual_rank]
  exact singleton_mass_le M (fun e => q (w e))

private def singletonBoundOn (N : Matroid E) (w : E → G) (H : AddSubgroup G) (n : ℕ) : Prop :=
  Nat.card H * (1 + mass N (project (QuotientAddGroup.mk' H) (fun e => {w e}))) ≤
    n + Nat.card H * rank N

omit [Finite E] in
private theorem singleton_bound_on_basis_periods (N : Matroid E) (w : E → G)
    (hb : Bound N (fun e => {w e})) :
    singletonBoundOn N w (periods (basisSums N w)) (basisSums N w).ncard := by
  rw [← sums_singletons N w]
  exact hb

private theorem integer_bound_of_nat (h r m n : ℕ) (hb : h * (1 + m) ≤ n + h * r) :
    (h : ℤ) * (1 + ((m : ℤ) - r)) ≤ (n : ℤ) := by
  have hz : (h : ℤ) * (1 + (m : ℤ)) ≤ (n : ℤ) + (h : ℤ) * (r : ℤ) := by
    exact_mod_cast hb
  rw [← add_sub_assoc, mul_sub]
  exact sub_le_iff_le_add.mpr hz

/-- Bounds for the two members of the dual pair give the larger of their
integer excesses on the same period quotient. -/
theorem symmetric_of_corank (M : Matroid E) (w : E → G)
    (hsmall : rank M ≤ 3 ∨ rank M✶ ≤ 3)
    (hbound : ∀ (N : Matroid E), rank N ≤ 3 ∨ rank N✶ ≤ 3 → Bound N (fun e => {w e})) :
    let S := basisSums M w
    let H := periods S
    let A := fun q : G ⧸ H => {e ∈ M.E | QuotientAddGroup.mk' H (w e) = q}
    (Nat.card H : ℤ) * (1 + max
      (((∑ᶠ q : G ⧸ H, rk M (A q) : ℕ) : ℤ) - (rank M : ℤ))
      (((∑ᶠ q : G ⧸ H, rk M✶ (A q) : ℕ) : ℤ) - (rank M✶ : ℤ))) ≤ (S.ncard : ℤ) := by
  intro S H A
  let m (N : Matroid E) := mass N (project (periodQuotient S) (fun e => {w e}))
  have hm (N : Matroid E) (hground : N.E = M.E) :
      (∑ᶠ q : G ⧸ H, rk N (A q)) = m N := by
    unfold m mass
    apply finsum_congr
    intro q
    have ha : A q = fibre (project (periodQuotient S) (fun e => {w e})) q ∩ M.E := by
      ext e
      change (e ∈ M.E ∧ QuotientAddGroup.mk' H (w e) = q) ↔
        q ∈ (periodQuotient S) '' ({w e} : Set G) ∧ e ∈ M.E
      rw [Set.image_singleton, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
    simp only [ha, ← hground, rk, N.eRk_inter_ground]
  rw [hm M rfl, hm M✶ Matroid.dual_ground]

  have hsmall_dual : rank M✶ ≤ 3 ∨ rank M✶✶ ≤ 3 := by
    rw [Matroid.dual_dual]
    exact hsmall.symm
  have hM := singleton_bound_on_basis_periods M w (hbound M hsmall)
  have hD := singleton_bound_on_basis_periods M✶ w (hbound M✶ hsmall_dual)
  rw [basisSums_dual_periods M w, basisSums_dual_card M w] at hD

  let d (N : Matroid E) : ℤ := (m N : ℤ) - (rank N : ℤ)
  have hprimal : (Nat.card H : ℤ) * (1 + d M) ≤ (S.ncard : ℤ) :=
    integer_bound_of_nat _ _ _ _ hM
  have hdual : (Nat.card H : ℤ) * (1 + d M✶) ≤ (S.ncard : ℤ) :=
    integer_bound_of_nat _ _ _ _ hD
  change (Nat.card H : ℤ) * (1 + max (d M) (d M✶)) ≤ (S.ncard : ℤ)
  rcases le_total (d M) (d M✶) with h | h
  · rw [max_eq_right h]
    exact hdual
  · rw [max_eq_left h]
    exact hprimal

end SS3
