import Article.Walk

namespace OrthoColor
open Finset
open scoped symmDiff
noncomputable section
set_option maxHeartbeats 760000
variable {n : ℕ}

theorem pair_eig (dn : 2 ∣ n) {s : Vertex n} (h : s.card = 2) :
    ((n:ℝ)-1) * eig s = -((bal n).card:ℝ) := by
  have e := recurrence dn ∅ s h
  simp only [card_empty,Nat.cast_zero,zero_add,sub_zero,one_mul,eig_empty] at e
  linarith

theorem absolute_bound (dn : 2 ∣ n) (s : Vertex n) (mid : s.card ≤ n/2) (pos : 0 < s.card) :
    |((n:ℝ)-1)*eig s| ≤ (bal n).card ∧
      (s.card ≠ 2 → |((n:ℝ)-1)*eig s| < (bal n).card) := by
  induction s using WellFounded.induction (measure (fun s : Vertex n => s.card)).wf with
  | h s ih =>
    by_cases h : s.card = 1
    · rw [single_eig dn s h,mul_zero,abs_zero]
      exact ⟨(bal_pos n).le,fun _ => bal_pos n⟩
    by_cases h2 : s.card = 2
    · rw [pair_eig dn h2,abs_neg,abs_of_nonneg (bal_pos n).le]
      exact ⟨le_rfl,fun ne => (ne h2).elim⟩
    obtain ⟨t,_,et⟩ := exists_subset_card_eq (s:=s) (n:=s.card-2) (by omega)
    have ht : s.card = t.card+2 := by omega
    have ub := (ih t (show t.card < s.card by omega) (by omega) (by omega)).1
    have eq := recurrence dn t s ht
    have lt : (t.card:ℝ)+1 < (n:ℝ)-t.card-1 := by
      have e : (t.card:ℝ)+2+((t.card:ℝ)+2) ≤ n := by exact_mod_cast (show t.card+2+(t.card+2) ≤ n by omega)
      linarith
    have p : 0 < (t.card:ℝ)+1 := by positivity
    have e : ((n:ℝ)-t.card-1)*(((n:ℝ)-1)*eig s) =
        -(((t.card:ℝ)+1)*(((n:ℝ)-1)*eig t)) := by
      linear_combination ((n:ℝ)-1)*eq
    have ae := congrArg abs e
    rw [abs_neg,abs_mul,abs_mul ((t.card:ℝ)+1),abs_of_pos p,abs_of_pos (p.trans lt)] at ae
    have strict : |((n:ℝ)-1)*eig s| < (bal n).card := by
      apply lt_of_mul_lt_mul_left _ (p.trans lt).le
      rw [ae]
      exact (mul_le_mul_of_nonneg_left ub p.le).trans_lt
        (mul_lt_mul_of_pos_right lt (bal_pos n))
    exact ⟨strict.le,fun _ => strict⟩

theorem shift_zero (n : ℕ) : shift (∅ : Vertex n) = n * ((bal n).card:ℝ) := by
  rw [shift,eig_empty];ring

theorem min_level (dn : 4 ∣ n) (n0 : n ≠ 0) (s : Vertex n) :
    0 ≤ shift s ∧ (shift s = 0 → s.card = 2 ∨ (sᶜ).card = 2) := by
  have even := dvd_trans (by decide : 2 ∣ 4) dn
  have half (t : Vertex n) (ht : t.card ≤ n/2) : 0 ≤ shift t ∧ (shift t = 0 → t.card = 2) := by
    by_cases h : t = ∅
    · subst t
      rw [shift_zero]
      have h := mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero n0)) (bal_pos n)
      exact ⟨h.le,fun he => (h.ne' he).elim⟩
    obtain ⟨b,b'⟩ := absolute_bound even t ht (card_pos.mpr (ne_empty_iff_nonempty.mp h))
    unfold shift
    refine ⟨by linarith [(abs_le.mp b).1],fun e => Classical.byContradiction fun ne => ?_⟩
    linarith [(abs_lt.mp (b' ne)).1]
  by_cases small : s.card ≤ n/2
  · exact ⟨(half s small).1, fun e => .inl ((half s small).2 e)⟩
  have h := half sᶜ (by rw [card_compl,Fintype.card_fin];omega)
  rw [show shift sᶜ = shift s by rw [shift,eig_compl dn,shift]] at h
  exact ⟨h.1,fun e => .inr (h.2 e)⟩

end
end OrthoColor
