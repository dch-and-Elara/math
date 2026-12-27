import GuardGrowth.Rates

namespace Width.GuardGrowth

open scoped Matrix Classical BigOperators

variable {A S : Type*} [Fintype A] [Fintype S] {r : A → A → Prop}

theorem template_column_le (e : Template A S) (u : S) :
    (∑ v, templateMatrix e v u) ≤ Fintype.card S * Fintype.card A := by
  calc
    _ ≤ ∑ _ : S, Fintype.card A := Finset.sum_le_sum (fun v _ =>
      Fintype.card_le_of_injective (fun a : {a : A // (u,a,v) ∈ e} => a.val) Subtype.val_injective)
    _ = _ := by simp

theorem GuardPath.column_le {g h : Snapshot S} {n : ℕ} (p : GuardPath r g h n) (u : S) :
    (∑ v, p.countMatrix v u) ≤ (Fintype.card S * Fintype.card A)^n := by
  induction p with
  | nil => simp [countMatrix, Matrix.one_apply]
  | @snoc h j n p e H ih =>
    simp only [countMatrix,Matrix.mul_apply]
    rw [Finset.sum_comm,pow_succ']
    calc
      _ = ∑ k, (∑ v, templateMatrix e v k) * p.countMatrix k u := by simp [Finset.sum_mul]
      _ ≤ ∑ k, (Fintype.card S * Fintype.card A) * p.countMatrix k u :=
        Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (template_column_le e k))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ ih

theorem productMax_le (r : A → A → Prop) (s : S) (a : A) {n : ℕ} (hn : 0 < n) :
    productMax r s a n ≤ Fintype.card S * (Fintype.card S * Fintype.card A)^n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨f,hf⟩ := exists_productMax r s a (n+1)
    have hne : matrixWord (fun i => (f i).lifted) (n+1) ≠ 0 := by
      intro he
      have hp := productMax_pos r s a (n+1)
      simp [hf, he, entrySum] at hp
    obtain ⟨p,hp⟩ := exists_path_of_product f n hne
    rw [hf,hp,entrySum_lift]
    calc
      entrySum p.countMatrix = ∑ u, ∑ v, p.countMatrix v u :=
        Finset.sum_comm (f := fun v u => p.countMatrix v u)
      _ ≤ ∑ _ : S, (Fintype.card S * Fintype.card A)^(n+1) :=
        Finset.sum_le_sum (fun u _ => p.column_le u)
      _ = _ := by simp

theorem log_gap {n k : ℕ} (hn : 0 < n) {b M L : ℝ} (hb : 0 < b)
    (hm : 0 < M) (hl : 0 < L) (hle : b ≤ M * L^n) :
    Real.log (b ^ (n : ℝ)⁻¹) - Real.log (b ^ ((n+k : ℕ) : ℝ)⁻¹) ≤
      k * (n * Real.log L + Real.log M) / ((n : ℝ)*(n+k)) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_log hb hle
  rw [Real.log_mul hm.ne' (pow_pos hl _).ne', Real.log_pow,add_comm] at hh
  rw [Real.log_rpow hb,Real.log_rpow hb,Nat.cast_add]
  calc
    _ = k * Real.log b / ((n : ℝ)*(n+k)) := by
      have hk : 0 < (n : ℝ) + k := by positivity
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (by positivity)

theorem bounded_width_log_gap (r : A → A → Prop) (s : S) (a : A) {n : ℕ} (hn : 0 < n) :
    let D := Fintype.card (GuardNode r s)
    let M := Fintype.card S
    let L := M * Fintype.card A
    Real.log (nthRoot (productMax r s a) n) -
      Real.log ((productMax r s a n : ℝ) ^ ((n + 2*D : ℕ) : ℝ)⁻¹) ≤
      ((2*D : ℕ) : ℝ) * (n * Real.log L + Real.log M) / ((n : ℝ)*(n + ((2*D : ℕ) : ℝ))) := by
  have hM := Fintype.card_pos_iff.mpr (show Nonempty S from ⟨s⟩)
  have hA := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩)
  dsimp only
  apply log_gap hn
  · exact_mod_cast productMax_pos r s a n
  · exact_mod_cast hM
  · exact_mod_cast Nat.mul_pos hM hA
  · exact_mod_cast productMax_le r s a hn

#print axioms productMax_le
#print axioms bounded_width_log_gap

end Width.GuardGrowth
