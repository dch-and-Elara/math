import Article.Spectrum

/-! Closed form of the eigenvalues on the balanced shell. -/
namespace OrthoColor
open Finset
open scoped symmDiff
noncomputable section
set_option maxHeartbeats 900000
variable {n : ℕ}

def normalized (s : Vertex n) : ℝ := eig s / (bal n).card

theorem eigenvector (s x : Vertex n) :
    (∑ z ∈ bal n, χ s (x ∆ z)) / (bal n).card = normalized s * χ s x := by
  simp_rw [χ_diff]
  rw [←mul_sum,normalized,eig]; ring

theorem chooseR (n k : ℕ) (h : k ≤ n) :
    (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
  have e := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n k)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using e

theorem weighted_step (dn : 2 ∣ n) (t s : Vertex n) (h : s.card = t.card+2) :
    eig s * n.choose s.card * ((t.card:ℝ)+2) =
    -(eig t * n.choose t.card) * ((n:ℝ)-t.card) := by
  have he : s.card ≤ n := by simpa using card_le_univ s
  have e := chooseR n (t.card+1) (by omega)
  rw [show t.card+1+1 = s.card by omega,Nat.cast_add,Nat.cast_one,←sub_sub,
    show (t.card:ℝ)+1+1 = (t.card:ℝ)+2 by ring] at e
  have g := recurrence dn t s h
  calc
    _ = (eig s * ((n:ℝ)-t.card-1)) * n.choose (t.card+1) := by
      rw [mul_assoc,e];ring
    _ = (-(eig t * ((t.card:ℝ)+1))) * n.choose (t.card+1) := by
      congr 1; linarith
    _ = -(eig t * ((n.choose (t.card+1):ℝ)*(t.card+1))) := by ring
    _ = _ := by rw [chooseR _ _ (by omega)];ring

theorem even_eig (dn : 2 ∣ n) (s : Vertex n) {j : ℕ} (h : s.card = 2*j) :
    eig s * n.choose (2*j) = (-1:ℝ)^j * (bal n).card * (n/2).choose j := by
  induction j generalizing s with
  | zero =>
    rw [Nat.mul_zero,card_eq_zero] at h
    simp [h]
  | succ j ih =>
    obtain ⟨t,_,et⟩ := exists_subset_card_eq (s:=s) (n:=2*j) (by omega)
    have e := weighted_step dn t s (by omega)
    rw [h,et,ih t et,Nat.cast_mul,Nat.cast_ofNat] at e
    have le : s.card ≤ n := by simpa using card_le_univ s
    have he : (n:ℝ) = 2*((n/2:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' dn).symm
    have eq := chooseR (n/2) j (by omega)
    apply mul_right_cancel₀ (by positivity : (2:ℝ)*j+2 ≠ 0)
    rw [e,pow_succ,he]
    linear_combination 2*(-1:ℝ)^j*(bal n).card*eq

theorem odd_eig (dn : 2 ∣ n) (s : Vertex n) {j : ℕ} (h : s.card = 2*j+1) :
    eig s = 0 := by
  induction j generalizing s with
  | zero => exact single_eig dn s (by omega)
  | succ j ih =>
    obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s:=s) (n:=2*j+1) (by omega)
    have e := recurrence dn t s (by omega)
    rw [ih t ht,mul_zero,zero_add] at e
    have h1 : s.card ≤ n := by simpa using card_le_univ s
    have h2 : (t.card:ℝ)+1 < n := by exact_mod_cast (show t.card+1 < n by omega)
    exact (mul_eq_zero.mp e).resolve_left (by linarith)

theorem normalized_even (dn : 2 ∣ n) (s : Vertex n) {j : ℕ} (h : s.card = 2*j) :
    normalized s = (-1:ℝ)^j * (n/2).choose j / n.choose (2*j) := by
  have c : (0:ℝ) < n.choose (2*j) := by
    exact_mod_cast Nat.choose_pos (show 2*j ≤ n by rw [←h];simpa using card_le_univ s)
  rw [normalized,div_eq_div_iff (bal_pos n).ne' c.ne',even_eig dn s h]
  ring

end
end OrthoColor
