import GuardGrowth.GrowthCounts
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Width.GuardGrowth

open Set Filter
open scoped Topology BigOperators

section Squeeze

variable (a b : ℕ → ℕ)

noncomputable def nthRoot (x : ℕ → ℕ) (n : ℕ) : ℝ := (x n : ℝ) ^ (n : ℝ)⁻¹

noncomputable def upperRate : ℝ := sSup (nthRoot a '' Ici 1)

theorem super_power (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (n k : ℕ) : a n ^ k ≤ a (n*k) := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (ha _ _)

theorem sub_power (hb : ∀ n m, b (n+m) ≤ b n * b m)
    (n k : ℕ) (hk : 0 < k) : b (n*k) ≤ b n ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simp
    · rw [pow_succ, Nat.mul_succ]
      exact (hb _ _).trans (Nat.mul_le_mul_right _ (ih (Nat.pos_of_ne_zero h)))

theorem root_comparison (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (hb : ∀ n m, b (n+m) ≤ b n * b m) (hab : ∀ n, a n ≤ b n)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : nthRoot a k ≤ nthRoot b n := by
  have he : a k ^ n ≤ b n ^ k := by
    apply (super_power a hzero ha k n).trans
    rw [Nat.mul_comm k n]
    exact (hab _).trans (sub_power b hb n k hk)
  have hl : 0 ≤ nthRoot a k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : 0 ≤ nthRoot b n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (pow_le_pow_iff_left₀ hl hr (Nat.mul_pos hk hn).ne').mp
  calc
    _ = (a k : ℝ)^n := by
      rw [pow_mul, nthRoot, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne']
    _ ≤ (b n : ℝ)^k := by exact_mod_cast he
    _ = _ := by
      rw [Nat.mul_comm k n, pow_mul,nthRoot, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']

theorem upperRate_le_root (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (hb : ∀ n m, b (n+m) ≤ b n * b m) (hab : ∀ n, a n ≤ b n)
    {n : ℕ} (hn : 0 < n) : upperRate a ≤ nthRoot b n := by
  unfold upperRate
  apply csSup_le (s := nthRoot a '' Ici (1 : ℕ))
    ⟨nthRoot a 1, mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp)⟩
  rintro _ ⟨k,hk,rfl⟩
  exact root_comparison a b hzero ha hb hab hn hk

theorem root_le_upperRate (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (hb : ∀ n m, b (n+m) ≤ b n * b m) (hab : ∀ n, a n ≤ b n)
    {k : ℕ} (hk : 0 < k) : nthRoot a k ≤ upperRate a := by
  unfold upperRate
  apply le_csSup (s := nthRoot a '' Ici (1 : ℕ)) ⟨nthRoot b 1, ?_⟩
    (mem_image_of_mem _ hk)
  rintro _ ⟨n,hn,rfl⟩
  exact root_comparison a b hzero ha hb hab (by decide) hn

theorem growth_squeeze (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (hb : ∀ n m, b (n+m) ≤ b n * b m) (hab : ∀ n, a n ≤ b n) (hap : ∀ n, 0 < a n)
    {D : ℕ} (hpad : ∀ n > 0, ∃ k ≤ D, b n ≤ a (n+k)) {n : ℕ} (hn : 0 < n) :
    (b n : ℝ) ^ ((n+D : ℕ) : ℝ)⁻¹ ≤ upperRate a ∧ upperRate a ≤ nthRoot b n := by
  have hR : 1 ≤ upperRate a := by
    have h := root_le_upperRate a b hzero ha hb hab (k := 1) (by decide)
    have ha1 : 1 ≤ (a 1 : ℝ) := by exact_mod_cast (hap 1)
    exact ha1.trans (by simpa [nthRoot] using h)
  have hRp : 0 ≤ upperRate a := by linarith
  obtain ⟨k,hk,hbA⟩ := hpad n hn
  have hn' : n+k ≠ 0 := by omega
  have hpow : (b n : ℝ) ≤ upperRate a ^ (n+D) := by
    calc
      _ ≤ (a (n+k) : ℝ) := by exact_mod_cast hbA
      _ = nthRoot a (n+k) ^ (n+k) := (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn').symm
      _ ≤ upperRate a ^ (n+k) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (root_le_upperRate a b hzero ha hb hab (by omega)) _
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  refine ⟨?_,upperRate_le_root a b hzero ha hb hab hn⟩
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) hpow
    (inv_nonneg.mpr (Nat.cast_nonneg (n+D)))
  rwa [Real.pow_rpow_inv_natCast hRp (by omega : n+D ≠ 0)] at hh

theorem tendsto_product_root (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (hb : ∀ n m, b (n+m) ≤ b n * b m) (hab : ∀ n, a n ≤ b n) (hap : ∀ n, 0 < a n)
    {D : ℕ} (hpad : ∀ n > 0, ∃ k ≤ D, b n ≤ a (n+k)) :
    Tendsto (nthRoot b) atTop (𝓝 (upperRate a)) := by
  let f (n : ℕ) : ℝ := b n
  have hB : Submultiplicative f := fun n m => by
    change (b (n+m) : ℝ) ≤ (b n : ℝ) * b m
    exact_mod_cast hb n m
  have ht : Tendsto (nthRoot b) atTop (𝓝 hB.lim) :=
    hB.tendsto_lim (fun n => Nat.cast_nonneg _)
  have hlow : upperRate a ≤ hB.lim := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    ((eventually_gt_atTop 0).mono (fun n hn => upperRate_le_root a b hzero ha hb hab hn))
  have hR : 1 ≤ upperRate a := by
    have h := root_le_upperRate a b hzero ha hb hab (k := 1) (by decide)
    have ha1 : 1 ≤ (a 1 : ℝ) := by exact_mod_cast (hap 1)
    exact ha1.trans (by simpa [nthRoot] using h)
  have hRp : 0 < upperRate a := by linarith
  have htInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htExp : Tendsto (fun n : ℕ => ((n+D : ℕ) : ℝ)*(n : ℝ)⁻¹) atTop (𝓝 1) := by
    have hcont : Tendsto (fun n : ℕ => 1 + (D : ℝ)*(n : ℝ)⁻¹) atTop (𝓝 (1 + D * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul htInv)
    simp only [mul_zero, add_zero] at hcont
    apply hcont.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    push_cast
    rw [add_mul,mul_inv_cancel₀ (by exact_mod_cast hn)]
  have htR : Tendsto (fun n : ℕ => (upperRate a) ^ (((n+D : ℕ) : ℝ)*(n : ℝ)⁻¹))
      atTop (𝓝 (upperRate a)) := by
    have hh := (Real.continuousAt_const_rpow (a := upperRate a) (b := 1) hRp.ne').tendsto.comp htExp
    rw [Real.rpow_one] at hh
    exact hh
  have hhi : hB.lim ≤ upperRate a := by
    apply le_of_tendsto_of_tendsto ht htR
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hlo := (growth_squeeze a b hzero ha hb hab hap hpad hn).1
    rw [Real.rpow_mul hRp.le, Real.rpow_natCast]
    have hBpow := pow_le_pow_left₀
      (Real.rpow_nonneg (Nat.cast_nonneg (b n)) _) hlo (n+D)
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega : n+D ≠ 0)] at hBpow
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hBpow (inv_nonneg.mpr (Nat.cast_nonneg _))
  rwa [le_antisymm hhi hlow] at ht

theorem tendsto_code_root (hzero : a 0 = 1) (ha : ∀ n m, a n * a m ≤ a (n+m))
    (hb : ∀ n m, b (n+m) ≤ b n * b m) (hab : ∀ n, a n ≤ b n) (hap : ∀ n, 0 < a n) :
    Tendsto (nthRoot a) atTop (𝓝 (upperRate a)) := by
  let invA (n : ℕ) := (a n : ℝ)⁻¹
  have hpos (n : ℕ) : 0 < (a n : ℝ) := by exact_mod_cast hap n
  have hinv : Submultiplicative invA := by
    intro n m
    have he : (a n : ℝ) * a m ≤ a (n+m) := by exact_mod_cast ha n m
    change (a (n+m) : ℝ)⁻¹ ≤ (a n : ℝ)⁻¹ * (a m : ℝ)⁻¹
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (hpos n) (hpos m)) he
  have hcast (n : ℕ) : invA n ^ (n : ℝ)⁻¹ = (nthRoot a n)⁻¹ :=
    Real.inv_rpow (Nat.cast_nonneg _) _
  have hi (n : ℕ) : 0 ≤ invA n := inv_nonneg.mpr (hpos n).le
  have ht : Tendsto (fun n => (nthRoot a n)⁻¹) atTop (𝓝 hinv.lim) := by
    simpa only [hcast] using hinv.tendsto_lim hi
  have hR1 : 1 ≤ upperRate a := by
    have h := root_le_upperRate a b hzero ha hb hab (k := 1) (by decide)
    have ha1 : 1 ≤ (a 1 : ℝ) := by exact_mod_cast (hap 1)
    exact ha1.trans (by simpa [nthRoot] using h)
  have hRp : 0 < upperRate a := by linarith
  have hlow : (upperRate a)⁻¹ ≤ hinv.lim := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_anti₀ (Real.rpow_pos_of_pos (hpos n) _) (root_le_upperRate a b hzero ha hb hab hn)
  have hLp := (inv_pos.mpr hRp).trans_le hlow
  have he : hinv.lim⁻¹ = upperRate a := by
    apply le_antisymm
    · simpa using inv_anti₀ (inv_pos.mpr hRp) hlow
    · unfold upperRate
      apply csSup_le (s := nthRoot a '' Ici (1 : ℕ))
        ⟨nthRoot a 1, mem_image_of_mem _ (show (1 : ℕ) ∈ Ici 1 by simp)⟩
      rintro _ ⟨k,hk,rfl⟩
      have h := hinv.lim_le_rpow hi (Nat.ne_of_gt (show 0 < k from hk))
      rw [hcast] at h
      simpa using inv_anti₀ hLp h
  simpa only [inv_inv, he] using ht.inv₀ hLp.ne'

end Squeeze

variable {A S : Type*} [Fintype A] [Fintype S]
  (r : A → A → Prop) (s : S) (a : A)

theorem bounded_width_growth_squeeze (hr : ∀ a, r a a) {n : ℕ} (hn : 0 < n) :
    (productMax r s a n : ℝ) ^ ((n + 2 * Fintype.card (GuardNode r s) : ℕ) : ℝ)⁻¹ ≤
      upperRate (codeMax r s) ∧ upperRate (codeMax r s) ≤ nthRoot (productMax r s a) n :=
  growth_squeeze _ _ (codeMax_zero r s a hr) (fun n m => codeMax_supermul r s a n m hr)
    (productMax_submul r s a) (fun n => codeMax_le_productMax r s a n hr)
    (fun n => codeMax_pos r s a n hr) (fun _ hn => productMax_padding r s a hr hn) hn

theorem lifted_growth_eq_bounded_width_rate (hr : ∀ a, r a a) :
    Tendsto (nthRoot (productMax r s a)) atTop (𝓝 (upperRate (codeMax r s))) :=
  tendsto_product_root _ _ (codeMax_zero r s a hr) (fun n m => codeMax_supermul r s a n m hr)
    (productMax_submul r s a) (fun n => codeMax_le_productMax r s a n hr)
    (fun n => codeMax_pos r s a n hr) (fun _ hn => productMax_padding r s a hr hn)

include a in
theorem accepted_growth_eq_bounded_width_rate (hr : ∀ a, r a a) :
    Tendsto (nthRoot (codeMax r s)) atTop (𝓝 (upperRate (codeMax r s))) :=
  tendsto_code_root _ _ (codeMax_zero r s a hr) (fun n m => codeMax_supermul r s a n m hr)
    (productMax_submul r s a) (fun n => codeMax_le_productMax r s a n hr)
    (fun n => codeMax_pos r s a n hr)

#print axioms bounded_width_growth_squeeze
#print axioms lifted_growth_eq_bounded_width_rate
#print axioms accepted_growth_eq_bounded_width_rate

end Width.GuardGrowth
