import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.MvPolynomial

namespace Network

open Set Finset Filter
open scoped _root_.Topology NNReal

variable {n : ℕ}

/-- Membership described by signs of a finite list of polynomials. The zero
    polynomial can be omitted from the list without changing any sign tests. -/
def FormatSignConditions (F : Finset (MvPolynomial (Fin n) ℝ)) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ x y, (∀ p ∈ F, (MvPolynomial.eval x p < 0 ↔ MvPolynomial.eval y p < 0) ∧
        (MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval y p = 0)) → (x ∈ S ↔ y ∈ S)

/-- A point off every polynomial zero locus has locally constant signs. -/
theorem format_sign_interior {F : Finset (MvPolynomial (Fin n) ℝ)} {S : Set (Fin n → ℝ)}
    (hF : FormatSignConditions F S) {x : Fin n → ℝ} (hx : x ∈ S)
    (hn : ∀ p ∈ F, MvPolynomial.eval x p ≠ 0) :
    x ∈ interior S := by
  rw [mem_interior_iff_mem_nhds]
  have hs (p : F) : ∀ᶠ y in 𝓝 x,
      (MvPolynomial.eval x p.val < 0 ↔ MvPolynomial.eval y p.val < 0) ∧
      (MvPolynomial.eval x p.val = 0 ↔ MvPolynomial.eval y p.val = 0) := by
    have hc : Continuous (fun y : Fin n → ℝ => MvPolynomial.eval y p.val) :=
      p.val.continuous_eval
    rcases lt_or_gt_of_ne (hn p p.property) with h | h
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
      exact ⟨iff_of_true h hy, iff_of_false h.ne hy.ne⟩
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with y hy
      exact ⟨iff_of_false h.not_gt hy.not_gt, iff_of_false h.ne' hy.ne'⟩
  have hs' : ∀ᶠ y in 𝓝 x, ∀ p : F,
      (MvPolynomial.eval x p.val < 0 ↔ MvPolynomial.eval y p.val < 0) ∧
      (MvPolynomial.eval x p.val = 0 ↔ MvPolynomial.eval y p.val = 0) :=
    Filter.eventually_all.mpr hs
  filter_upwards [hs'] with y hy
  exact (hF x y (fun p hp => hy ⟨p, hp⟩)).mp hx

theorem format_sign_zero_cover {F : Finset (MvPolynomial (Fin n) ℝ)} {S : Set (Fin n → ℝ)}
    (hf : FormatSignConditions F S) (hS : interior S = ∅) :
    ∀ x ∈ S, ∃ p ∈ F, p ≠ 0 ∧ MvPolynomial.eval x p = 0 := by
  classical
  intro x hx
  let H := F.erase 0
  have hH : FormatSignConditions H S := by
    intro y z h
    apply hf
    intro p hp
    by_cases he : p = 0
    · simp [he]
    · exact h p (mem_erase.mpr ⟨he, hp⟩)
  by_contra! hn
  have hi := format_sign_interior hH hx fun p hp =>
    hn p (mem_erase.mp hp).2 (mem_erase.mp hp).1
  simp [hS] at hi

/-- The §5.2 polynomial grid count. The total degrees are summed, so the proof
    also gives the predicate-count bound when the degrees are uniformly bounded. -/
theorem format_sign_grid_bound
    (F : Finset (MvPolynomial (Fin n) ℝ)) {S : Set (Fin n → ℝ)}
    (hf : FormatSignConditions F S) (hS : interior S = ∅)
    (A : Finset ℝ) (hA : A.Nonempty) :
    open Classical in
    ((Fintype.piFinset (fun _ : Fin n => A)).filter fun x => x ∈ S).card /
      ((A.card : ℚ≥0) ^ n) ≤ (∑ p ∈ F.erase 0, p.totalDegree : ℚ≥0) / A.card := by
  classical
  let Grid := Fintype.piFinset (fun _ : Fin n => A)
  let Z (p : MvPolynomial (Fin n) ℝ) := Grid.filter fun x => MvPolynomial.eval x p = 0
  let H := F.erase 0
  have hsub : Grid.filter (· ∈ S) ⊆ H.biUnion Z := by
    intro x hx
    obtain ⟨p, hp, hn, hz⟩ := format_sign_zero_cover hf hS x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨p, mem_erase.mpr ⟨hn, hp⟩, mem_filter.mpr ⟨(mem_filter.mp hx).1,hz⟩⟩
  have hcount : (Grid.filter (· ∈ S)).card ≤ ∑ p ∈ H, (Z p).card :=
    (Finset.card_le_card hsub).trans card_biUnion_le
  have hpp : 0 < (A.card : ℚ≥0) ^ n := pow_pos (by exact_mod_cast hA.card_pos) _
  calc
    _ ≤ (∑ p ∈ H, ((Z p).card : ℚ≥0)) / ((A.card : ℚ≥0) ^ n) := by
      apply div_le_div_of_nonneg_right _ hpp.le
      exact_mod_cast hcount
    _ = ∑ p ∈ H, (Z p).card / ((A.card : ℚ≥0) ^ n) := Finset.sum_div ..
    _ ≤ ∑ p ∈ H, (p.totalDegree : ℚ≥0) / A.card :=
      Finset.sum_le_sum fun p hp => MvPolynomial.schwartz_zippel_totalDegree (mem_erase.mp hp).1 A
    _ = _ := (Finset.sum_div ..).symm

/-- Explicit rearrangement of the small-success inequality from §5.2. -/
theorem format_power_success_bound {a η c C p q : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hc : 0 < c) (hpq : 0 < p + q) (h : c * η ^ p ≤ C * η ^ (-q) / a) :
    η ≤ ((C / c) ^ (p + q)⁻¹) * a ^ (-(p + q)⁻¹) := by
  have hC : 0 < C := by
    have h0 : 0 < C * η ^ (-q) / a := (mul_pos hc (Real.rpow_pos_of_pos hη _)).trans_le h
    have h1 : 0 < C * η ^ (-q) := by simpa using (lt_div_iff₀ ha).mp h0
    exact pos_of_mul_pos_left h1 (Real.rpow_nonneg hη.le _)
  have h1 : c * η ^ p * a ≤ C * η ^ (-q) := (le_div_iff₀ ha).mp h
  have h2 : c * η ^ (p + q) * a ≤ C := by
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hη.le q)
    rw [mul_assoc C, ← Real.rpow_add hη, neg_add_cancel, Real.rpow_zero, mul_one] at h3
    rw [Real.rpow_add hη]
    linarith only [show c * (η ^ p * η ^ q) * a = c * η ^ p * a * η ^ q by ring, h3]
  have h3 : η ^ (p + q) ≤ C / c / a := by
    apply (le_div_iff₀ ha).mpr
    apply (le_div_iff₀ hc).mpr
    linarith only [show η ^ (p + q) * a * c = c * η ^ (p + q) * a by ring, h2]
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hη.le _) h3 (inv_nonneg.mpr hpq.le)
  rw [← Real.rpow_mul hη.le, mul_inv_cancel₀ hpq.ne', Real.rpow_one,
    Real.div_rpow (div_nonneg hC.le hc.le) ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le] at hr
  exact hr

#print axioms Network.format_sign_grid_bound
#print axioms Network.format_power_success_bound

end Network
